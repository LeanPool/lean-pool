"""Divide the pool's projects into work for parallel build jobs.

A job can compile a module only together with everything it imports, from other
projects too. Projects that share much of that are therefore planned as one item,
so that one job compiles the shared modules once. An item too large for a job is
divided into parts, each a set of modules closed under imports. Modules that two
parts import are compiled in both. The modules near the root of a project import
most of it: a part with one of them would be the whole project again. They form the
tail, which the job that assembles the pool compiles once it has the parts.
"""

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass

# Summed build seconds of the modules that a four-core runner compiles in a second
# (ErdosNesetril alone: 66,286 s in 4 h 59 min, run 50909774185).
BUILD_RATE = 3.7
# A module goes to the tail when it and its imports cost more than this share of
# the project. The best share differs between projects, so each is tried.
TAIL_SHARES = (0.15, 0.25, 0.35, 0.5, 0.65, 0.8, 0.95)
# Projects are planned together when one makes a job spend this many summed seconds
# on modules of the other. Below it, compiling them twice costs less than the
# freedom to place the projects apart.
SHARED_SECONDS = 600.0
# Another part takes another runner. It must shorten the build by this much.
WORTHWHILE = 0.9


@dataclass(frozen=True)
class Item:
    """Work for one job: whole projects, or one part of projects divided together.

    `seconds` includes modules of other projects that the job compiles as imports.
    """

    projects: tuple[str, ...]
    modules: tuple[str, ...]
    seconds: float
    part: int = 0
    parts: int = 1


@dataclass(frozen=True)
class Split:
    """Modules of each part, the modules left over, and predicted seconds of each.

    `whole`, `slowest` and `elapsed` are times on a runner: of a job with the whole
    project, of the slowest part, and of that part followed by the tail.
    """

    parts: tuple[tuple[str, ...], ...]
    tail: tuple[str, ...]
    part_seconds: tuple[float, ...]
    tail_seconds: float
    whole: float
    slowest: float
    elapsed: float


def _ordered(imports: Mapping[str, Sequence[str]]) -> list[str]:
    """List the modules with every import before its importers."""
    order: list[str] = []
    entered: set[str] = set()
    for start in sorted(imports):
        stack = [(start, False)]
        while stack:
            module, done = stack.pop()
            if done:
                order.append(module)
            elif module not in entered:
                entered.add(module)
                stack.append((module, True))
                stack.extend((name, False) for name in imports[module])
    return order


def _members(bits: int) -> Iterator[int]:
    """The positions of the set bits, lowest first."""
    while bits:
        lowest = bits & -bits
        yield lowest.bit_length() - 1
        bits ^= lowest


class _Project:
    """A project's import graph. Module sets are the bits of an integer."""

    def __init__(
        self, imports: Mapping[str, Sequence[str]], seconds: Mapping[str, float]
    ) -> None:
        inside = {
            module: [name for name in imported if name in imports]
            for module, imported in imports.items()
        }
        self.order = _ordered(inside)
        position = {module: index for index, module in enumerate(self.order)}
        self.imports = [[position[n] for n in inside[m]] for m in self.order]
        self.seconds = [seconds[module] for module in self.order]
        self.closures: list[int] = []
        for index, imported in enumerate(self.imports):
            closure = 1 << index
            for name in imported:
                closure |= self.closures[name]
            self.closures.append(closure)
        self.closure_seconds = [self.total(closure) for closure in self.closures]
        self.whole = self.elapsed((1 << len(self.order)) - 1)

    def total(self, modules: int) -> float:
        """The summed build time of a set of modules."""
        return sum(self.seconds[index] for index in _members(modules))

    def elapsed(self, modules: int) -> float:
        """Seconds one job needs: limited by its cores or by the longest chain."""
        finished: dict[int, float] = {}
        for index in _members(modules):
            waits = (finished.get(name, 0.0) for name in self.imports[index])
            finished[index] = self.seconds[index] + max(waits, default=0.0)
        longest = max(finished.values(), default=0.0)
        return max(self.total(modules) / BUILD_RATE, longest)

    def divide(self, count: int, share: float) -> tuple[list[int], int]:
        """Give each module and its imports to the part that grows least."""
        everything = range(len(self.order))
        limit = share * self.total((1 << len(self.order)) - 1)
        tail = sum(1 << i for i in everything if self.closure_seconds[i] > limit)
        parts, loads, placed = [0] * count, [0.0] * count, tail
        for index in sorted(everything, key=lambda i: (-self.closure_seconds[i], i)):
            if placed >> index & 1:
                continue
            closure = self.closures[index]
            added = [self.total(closure & ~part) for part in parts]
            chosen = min(range(count), key=lambda i: (loads[i] + added[i], i))
            parts[chosen] |= closure
            loads[chosen] += added[chosen]
            placed |= closure
        return [part for part in parts if part], tail

    def split(self, count: int, share: float) -> Split:
        """Describe one way to divide the project."""
        parts, tail = self.divide(count, share)
        slowest = max((self.elapsed(part) for part in parts), default=0.0)
        return Split(
            parts=tuple(self.names(part) for part in parts),
            tail=self.names(tail),
            part_seconds=tuple(self.total(part) for part in parts),
            tail_seconds=self.total(tail),
            whole=self.whole,
            slowest=slowest,
            elapsed=slowest + self.elapsed(tail),
        )

    def names(self, modules: int) -> tuple[str, ...]:
        """The names of a set of modules, imports first."""
        return tuple(self.order[index] for index in _members(modules))


def split_project(
    imports: Mapping[str, Sequence[str]], seconds: Mapping[str, float], limit: float
) -> Split | None:
    """Divide a project so that no part costs more than `limit` seconds, if it can.

    Takes the fewest parts that stay below the limit, and one more only when that
    shortens the build. None when no division is worth another runner, as with a
    project whose modules form one long chain.

    Args:
        imports: What each of the project's modules imports. Modules outside the
            project may be named and are ignored.
        seconds: The build time of each of the project's modules.
        limit: The summed build seconds one job should carry.
    """
    return _best_split(_Project(imports, seconds), limit)


def _best_split(project: _Project, limit: float) -> Split | None:
    """Divide a project as `split_project` describes."""
    total = sum(project.seconds)
    if total <= limit:
        return None
    best: Split | None = None
    shortest = project.whole
    for count in range(2, int(total // limit) + 3):
        tries = [project.split(count, share) for share in TAIL_SHARES]
        found = min(
            (split for split in tries if len(split.parts) > 1),
            key=lambda split: split.elapsed,
            default=None,
        )
        if found is None or found.elapsed > WORTHWHILE * shortest:
            continue
        best, shortest = found, found.elapsed
        if max(best.part_seconds) <= limit:
            break
    return best


def _with_imports(
    modules: Sequence[str], imports: Mapping[str, Sequence[str]]
) -> set[str]:
    """These modules and all that they import, directly or not."""
    seen, queue = set(modules), list(modules)
    while queue:
        for name in imports[queue.pop()]:
            if name in imports and name not in seen:
                seen.add(name)
                queue.append(name)
    return seen


def _groups(
    projects: Mapping[str, Sequence[str]],
    owners: Mapping[str, str],
    closures: Mapping[str, set[str]],
    seconds: Mapping[str, float],
) -> list[list[str]]:
    """Put projects together that make a job compile much of each other."""
    leader = {name: name for name in projects}

    def lead(name: str) -> str:
        while leader[name] != name:
            name = leader[name]
        return name

    for project in sorted(projects):
        shared: dict[str, float] = {}
        for module in closures[project]:
            owner = owners.get(module, project)
            if owner != project:
                shared[owner] = shared.get(owner, 0.0) + seconds[module]
        for owner in sorted(shared):
            if shared[owner] > SHARED_SECONDS:
                first, second = sorted((lead(project), lead(owner)))
                leader[second] = first
    groups: dict[str, list[str]] = {}
    for name in sorted(projects):
        groups.setdefault(lead(name), []).append(name)
    return list(groups.values())


def _worth_dividing(splits: Sequence[Split], ordinary: float) -> list[bool]:
    """Choose the divisions that together make the whole build shortest.

    The tails of all divided projects are compiled in one job after the slowest
    part. A project that takes no longer than a job the build waits for anyway
    therefore stays whole, so only the length below which none is divided is open.

    Args:
        splits: The best division of each project that is too large for a job.
        ordinary: The seconds that the slowest job without any of them takes.
    """

    def elapsed(longest_whole: float) -> float:
        divided = [split for split in splits if split.whole > longest_whole]
        tails = [split.elapsed - split.slowest for split in divided]
        summed = sum(split.tail_seconds for split in divided) / BUILD_RATE
        slowest = max((split.slowest for split in divided), default=0.0)
        return max(ordinary, longest_whole, slowest) + max(summed, *tails, 0.0)

    lengths = [0.0, *sorted(split.whole for split in splits)]
    longest_whole = min(lengths, key=lambda length: (elapsed(length), length))
    return [split.whole > longest_whole for split in splits]


def build_items(
    projects: Mapping[str, Sequence[str]],
    imports: Mapping[str, Sequence[str]],
    seconds: Mapping[str, float],
    limits: Mapping[str, float],
) -> tuple[list[Item], float]:
    """Divide projects into items that a job can build within its share.

    Args:
        projects: The modules of each project to build.
        imports: What each module of the pool imports.
        seconds: The build time of each module of the pool.
        limits: For each project, the summed build seconds one job should carry.

    Returns:
        The items, and the summed seconds left to the job that assembles the pool.
    """
    owners = {name: project for project, names in projects.items() for name in names}
    closures = {name: _with_imports(m, imports) for name, m in projects.items()}
    whole: list[Item] = []
    large: list[tuple[Item, Split]] = []
    longest = 0.0
    for group in _groups(projects, owners, closures, seconds):
        needed = set().union(*(closures[name] for name in group))
        graph = {module: imports[module] for module in needed}
        limit = min(limits[name] for name in group)
        project = _Project(graph, seconds)
        split = _best_split(project, limit)
        modules = tuple(module for name in group for module in projects[name])
        item = Item(tuple(group), modules, sum(seconds[module] for module in needed))
        if split is None:
            whole.append(item)
            longest = max(longest, project.whole)
        else:
            large.append((item, split))
    # The projects that stay whole fill jobs up to the limit, if they are enough.
    filled = min(sum(item.seconds for item in whole), *limits.values()) / BUILD_RATE
    chosen = _worth_dividing([split for _, split in large], max(filled, longest))
    items, tail = whole, 0.0
    for (item, split), divide in zip(large, chosen, strict=True):
        if not divide:
            items.append(item)
            continue
        tail += split.tail_seconds
        own = set(item.modules)
        items.extend(
            Item(
                item.projects,
                tuple(module for module in part if module in own),
                cost,
                index,
                len(split.parts),
            )
            for index, (part, cost) in enumerate(
                zip(split.parts, split.part_seconds, strict=True), start=1
            )
        )
    return items, tail
