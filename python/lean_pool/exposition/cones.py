"""Per-declaration dependency metrics for the all-declarations viewer.

Given the intra-project dependency lists of one shard, computes for every
node its direct dependent count and the sizes of its two transitive cones:
the *dependency cone* (everything it transitively uses) and the *dependent
cone* (everything that transitively uses it). Both exclude the node itself.

Cones are accumulated over the SCC condensation as Python integer bitsets:
components come out of Tarjan dependencies-first, so one forward pass adds each
component's cone to those of the components that depend on it, and one backward
pass does the same for its dependencies. Cycles (mutual
recursion) therefore count every other member of the cycle in both cones.

Only the sizes are kept. A whole cone per component takes a number of bits
quadratic in the project's declarations (7.4 GiB measured for the 190,220 of
``Freely290``, which a 16 GB runner did not survive), so the node ids are
covered one window at a time: a pass keeps the window's bits of every cone,
adds their count, and the next pass replaces them.
"""

from __future__ import annotations

from dataclasses import dataclass

from lean_pool.exposition.layout import strongly_connected_components

# Bits all the cones of one pass may hold together (512 MiB).
PASS_BITS = 1 << 32


@dataclass
class ConeMetrics:
    """Per-node metrics, indexed by shard-local node id."""

    dependent_counts: list[int]
    dependency_cone_sizes: list[int]
    dependent_cone_sizes: list[int]


def _neighbor_components(
    components: list[list[int]],
    component_of: list[int],
    neighbors: list[list[int]],
) -> list[list[int]]:
    """List, for every component, the other components its members touch."""
    touched: list[list[int]] = []
    for component_index, members in enumerate(components):
        others = {
            component_of[neighbor] for node in members for neighbor in neighbors[node]
        }
        others.discard(component_index)
        touched.append(list(others))
    return touched


def _component_cone_sizes(
    components: list[list[int]],
    users: list[list[int]],
    order: range,
    window: int,
) -> list[int]:
    """Count each component's members and all the nodes that it reaches.

    ``users`` lists the components that reach a component in one step, and
    ``order`` has every component before its users. A cone is handed to the users
    and dropped, and in most windows most cones are empty and cost nothing.
    """
    sizes = [0] * len(components)
    node_count = sum(len(members) for members in components)
    rank_of = [0] * node_count
    for rank, component_index in enumerate(order):
        for node in components[component_index]:
            rank_of[node] = rank
    for start in range(0, node_count, window):
        nodes = range(start, min(start + window, node_count))
        cones = [0] * len(components)
        for node in nodes:
            cones[order[rank_of[node]]] |= 1 << (node - start)
        # No component before the window's first one reaches the window.
        for rank in range(min(rank_of[start : nodes.stop]), len(order)):
            component_index = order[rank]
            bits = cones[component_index]
            if bits:
                sizes[component_index] += bits.bit_count()
                for user in users[component_index]:
                    cones[user] |= bits
                cones[component_index] = 0
    return sizes


def compute_cone_metrics(
    dependencies: list[list[int]], pass_bits: int = PASS_BITS
) -> ConeMetrics:
    """Return dependent counts and transitive cone sizes for every node.

    ``dependencies[n]`` lists the node ids that node ``n`` depends on
    (self references already removed). ``pass_bits`` bounds the memory of
    the cone bitsets and does not change the result.
    """
    node_count = len(dependencies)
    dependents: list[list[int]] = [[] for _ in range(node_count)]
    for node, node_dependencies in enumerate(dependencies):
        for dependency in node_dependencies:
            dependents[dependency].append(node)
    components = strongly_connected_components(dependencies)
    component_of = [0] * node_count
    for component_index, members in enumerate(components):
        for node in members:
            component_of[node] = component_index
    forward = range(len(components))
    backward = range(len(components) - 1, -1, -1)
    window = max(1, pass_bits // max(1, len(components)))
    used_by = _neighbor_components(components, component_of, dependents)
    uses = _neighbor_components(components, component_of, dependencies)
    dependency_sizes = _component_cone_sizes(components, used_by, forward, window)
    dependent_sizes = _component_cone_sizes(components, uses, backward, window)
    # A component's count includes its own members, hence the node itself.
    dependency_cone_sizes = [
        dependency_sizes[component_of[node]] - 1 for node in range(node_count)
    ]
    return ConeMetrics(
        dependent_counts=[len(nodes) for nodes in dependents],
        dependency_cone_sizes=dependency_cone_sizes,
        dependent_cone_sizes=[
            dependent_sizes[component_of[node]] - 1 for node in range(node_count)
        ],
    )
