"""Tests for dividing one large project between parallel build jobs."""

import random

import pytest

from lean_pool.project_split import (
    BUILD_RATE,
    SHARED_SECONDS,
    Split,
    build_items,
    split_project,
)

HOUR = 3600.0


def _check(imports: dict[str, list[str]], split: Split) -> None:
    """Every module is built, and no part needs a module it does not have."""
    parts = [set(part) for part in split.parts]
    assert set(split.tail).union(*parts) == set(imports)
    assert not set(split.tail) & set().union(*parts)
    for part in parts:
        for module in part:
            assert {name for name in imports[module] if name in imports} <= part


def test_independent_certificates_are_shared_out_evenly() -> None:
    """The common case: many expensive leaves on a cheap base, and one index."""
    leaves = {f"P.Cert{index}": ["P.Base", "Mathlib.Order"] for index in range(40)}
    imports = {"P.Base": ["Mathlib.Order"], **leaves, "P": list(leaves)}
    seconds = dict.fromkeys(imports, HOUR / 2) | {"P.Base": 60.0, "P": 1.0}
    split = split_project(imports, seconds, 12 * HOUR)
    assert split is not None
    _check(imports, split)
    assert len(split.parts) == 2
    assert split.tail == ("P",)
    assert split.part_seconds == pytest.approx((10 * HOUR + 60, 10 * HOUR + 60))
    assert split.elapsed == pytest.approx((10 * HOUR + 60 + 1) / BUILD_RATE, rel=0.01)


def test_more_work_gets_more_parts() -> None:
    """A growing project is divided further, without a list to maintain."""
    counts = []
    for leaves in (20, 50, 100):
        imports = {f"P.Cert{index}": [] for index in range(leaves)}
        split = split_project(imports, dict.fromkeys(imports, HOUR / 2), 12 * HOUR)
        counts.append(1 if split is None else len(split.parts))
    assert counts == [1, 3, 5]


def test_a_project_below_the_limit_stays_whole() -> None:
    """An optimized project is no longer divided once its times say so."""
    imports = {f"P.Cert{index}": [] for index in range(40)}
    assert split_project(imports, dict.fromkeys(imports, HOUR / 2), 12 * HOUR)
    assert split_project(imports, dict.fromkeys(imports, HOUR / 4), 12 * HOUR) is None


def test_a_chain_of_imports_stays_whole() -> None:
    """More runners cannot shorten a chain, so it gets no second one."""
    imports = {f"P.Step{index:02d}": [f"P.Step{index - 1:02d}"] for index in range(40)}
    assert split_project(imports, dict.fromkeys(imports, HOUR), 12 * HOUR) is None


@pytest.mark.parametrize("seed", range(5))
def test_random_graphs_are_divided_completely_and_repeatably(seed: int) -> None:
    """Parts stay closed under imports, whatever the order of the input."""
    source = random.Random(seed)
    names = [f"P.M{index:03d}" for index in range(300)]
    imports = {
        name: source.sample(names[:index], min(index, source.randint(0, 3)))
        for index, name in enumerate(names)
    }
    seconds = {name: source.uniform(1, 600) for name in names}
    split = split_project(imports, seconds, 4 * HOUR)
    shuffled = source.sample(names, len(names))
    assert split == split_project({n: imports[n] for n in shuffled}, seconds, 4 * HOUR)
    if split is not None:
        _check(imports, split)


def test_projects_are_grouped_by_the_work_they_share() -> None:
    """A cheap import may be compiled twice; an expensive one is compiled once."""
    projects = {
        "Library": ["Library.Heavy", "Library.Light"],
        "Reader": ["Reader.Main"],
        "Far": ["Far.Main"],
        "Alone": ["Alone.Main"],
    }
    imports = {
        "Library.Heavy": [],
        "Library.Light": ["Mathlib.Order"],
        "Reader.Main": ["Library.Heavy"],
        "Far.Main": ["Library.Light"],
        "Alone.Main": [],
    }
    seconds = dict.fromkeys(imports, 100.0) | {"Library.Heavy": SHARED_SECONDS + 1}
    items, tail = build_items(projects, imports, seconds, dict.fromkeys(projects, HOUR))
    assert tail == 0
    assert {item.projects: item.seconds for item in items} == {
        ("Library", "Reader"): SHARED_SECONDS + 201,
        # A job with `Far` also compiles the light module.
        ("Far",): 200,
        ("Alone",): 100,
    }
    assert all(item.part == 0 for item in items)


def test_a_large_group_is_divided_across_its_projects() -> None:
    """Parts may hold modules of several projects, and lose none."""
    library = [f"Library.Cert{index:02d}" for index in range(30)]
    reader = [f"Reader.Cert{index:02d}" for index in range(30)]
    imports: dict[str, list[str]] = {name: [] for name in library}
    imports |= {name: [library[index]] for index, name in enumerate(reader)}
    seconds = dict.fromkeys(imports, HOUR / 2)
    projects = {"Library": library, "Reader": reader}
    limits = dict.fromkeys(projects, 12 * HOUR)
    items, tail = build_items(projects, imports, seconds, limits)
    assert len(items) == 3 and tail == 0
    assert {module for item in items for module in item.modules} == set(imports)
    # Nothing is compiled twice: each reader is with the certificate it imports.
    assert sum(item.seconds for item in items) == pytest.approx(30 * HOUR)


def _chained(name: str, wide: int, chain: int) -> dict[str, list[str]]:
    """`wide` independent modules, then a chain of `chain` that needs them all."""
    leaves = {f"{name}.Leaf{index:02d}": [] for index in range(wide)}
    steps = {f"{name}.Step00": list(leaves)}
    steps |= {
        f"{name}.Step{i:02d}": [f"{name}.Step{i - 1:02d}"] for i in range(1, chain)
    }
    return leaves | steps


def _divided(names: list[str], graph: dict[str, list[str]], hours: float) -> set[str]:
    """The projects that are divided when every module takes `hours`."""
    projects = {n: [m for m in graph if m.startswith(f"{n}.")] for n in names}
    limits = dict.fromkeys(projects, 12 * HOUR)
    items, tail = build_items(
        projects, graph, dict.fromkeys(graph, hours * HOUR), limits
    )
    built = {module for item in items for module in item.modules}
    assert tail == pytest.approx(hours * HOUR * len(set(graph) - built))
    return {name for item in items if item.part for name in item.projects}


def test_leftovers_of_all_projects_count_together() -> None:
    """One job compiles every tail, after the slowest part: they add up."""
    one = _chained("P0", wide=60, chain=6)
    assert _divided(["P0"], one, 0.25) == {"P0"}
    names = [f"P{index}" for index in range(8)]
    many = {k: v for name in names for k, v in _chained(name, 60, 6).items()}
    # Eight tails would take longer than the division of their projects saves.
    assert _divided(names, many, 0.25) == set()


def test_a_project_no_longer_than_an_unavoidable_job_stays_whole() -> None:
    """A long chain sets the length of the build, so dividing others is no use."""
    wide = _chained("Wide", wide=56, chain=1)
    chain = {f"Chain.S{i:02d}": [f"Chain.S{i - 1:02d}"] for i in range(1, 60)}
    chain |= {"Chain.S00": []}
    assert _divided(["Wide"], wide, 0.25) == {"Wide"}
    assert _divided(["Wide", "Chain"], wide | chain, 0.25) == set()
