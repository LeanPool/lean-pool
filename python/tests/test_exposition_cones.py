"""Tests for per-declaration dependency cone metrics."""

from __future__ import annotations

import random
import tracemalloc

import pytest

from lean_pool.exposition.cones import compute_cone_metrics


def test_chain_and_diamond() -> None:
    """Cones are transitive and exclude the node itself; counts are direct."""
    # 0 <- 1 <- 3, 0 <- 2 <- 3 (3 depends on 1 and 2, both depend on 0),
    # 4 depends on 3, 5 is isolated.
    dependencies = [[], [0], [0], [1, 2], [3], []]
    metrics = compute_cone_metrics(dependencies)
    assert metrics.dependent_counts == [2, 1, 1, 1, 0, 0]
    assert metrics.dependency_cone_sizes == [0, 1, 1, 3, 4, 0]
    assert metrics.dependent_cone_sizes == [4, 2, 2, 1, 0, 0]


def test_cycle_members_count_each_other() -> None:
    """Members of a cycle appear in each other's cones exactly once."""
    # 0 <-> 1 (mutual recursion), 2 depends on 1.
    dependencies = [[1], [0], [1]]
    metrics = compute_cone_metrics(dependencies)
    assert metrics.dependent_counts == [1, 2, 0]
    assert metrics.dependency_cone_sizes == [1, 1, 2]
    assert metrics.dependent_cone_sizes == [2, 2, 0]


def test_empty_graph() -> None:
    """No nodes yields empty metric lists."""
    metrics = compute_cone_metrics([])
    assert metrics.dependent_counts == []
    assert metrics.dependency_cone_sizes == []
    assert metrics.dependent_cone_sizes == []


def reachable_counts(adjacency: list[list[int]]) -> list[int]:
    """Count the other nodes each node reaches, by plain search."""
    counts = []
    for start in range(len(adjacency)):
        seen = {start}
        stack = [start]
        while stack:
            for neighbor in adjacency[stack.pop()]:
                if neighbor not in seen:
                    seen.add(neighbor)
                    stack.append(neighbor)
        counts.append(len(seen) - 1)
    return counts


@pytest.mark.parametrize("pass_bits", [1, 7, 64, 500, 1 << 32])
def test_cone_sizes_do_not_depend_on_the_window(pass_bits: int) -> None:
    """Every window width gives the sizes a plain search finds, cycles included."""
    generator = random.Random(290)
    node_count = 60
    dependencies = [
        sorted(
            {
                other
                for other in generator.sample(range(node_count), 3)
                # Mostly earlier nodes, with a few back edges to make cycles.
                if other != node and (other < node or generator.random() < 0.1)
            }
        )
        for node in range(node_count)
    ]
    dependents: list[list[int]] = [[] for _ in range(node_count)]
    for node, node_dependencies in enumerate(dependencies):
        for dependency in node_dependencies:
            dependents[dependency].append(node)
    metrics = compute_cone_metrics(dependencies, pass_bits=pass_bits)
    assert metrics.dependency_cone_sizes == reachable_counts(dependencies)
    assert metrics.dependent_cone_sizes == reachable_counts(dependents)
    assert metrics.dependent_counts == [len(nodes) for nodes in dependents]


def test_cone_memory_follows_the_window_not_the_project() -> None:
    """Whole cones for 190,220 declarations took 7.4 GiB and stopped the runner.

    In a chain every cone is half the project, so whole cones for these
    12,000 nodes take 34 MB; the windows of this call may hold 0.5 MiB.
    """
    node_count = 12_000
    dependencies = [[node - 1] if node else [] for node in range(node_count)]
    tracemalloc.start()
    try:
        metrics = compute_cone_metrics(dependencies, pass_bits=1 << 22)
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    assert metrics.dependency_cone_sizes == list(range(node_count))
    assert metrics.dependent_cone_sizes == list(range(node_count - 1, -1, -1))
    assert peak < 8_000_000
