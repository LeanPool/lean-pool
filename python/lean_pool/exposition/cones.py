"""Per-declaration dependency metrics for the all-declarations viewer.

Given the intra-project dependency lists of one shard, computes for every
node its direct dependent count and the sizes of its two transitive cones:
the *dependency cone* (everything it transitively uses) and the *dependent
cone* (everything that transitively uses it). Both exclude the node itself.

Cones are accumulated over the SCC condensation as Python integer bitsets:
components come out of Tarjan dependencies-first, so one forward pass unions
each component's members with the cones of the components it depends on,
and one backward pass does the same for dependents. Cycles (mutual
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
    component_of: list[int],
    neighbors: list[list[int]],
    order: range,
    pass_bits: int,
) -> list[int]:
    """Count each component's members and all they reach through ``neighbors``.

    ``order`` must list every component after all components reachable from
    it through ``neighbors``.
    """
    sizes = [0] * len(components)
    if not components:
        return sizes
    touched = _neighbor_components(components, component_of, neighbors)
    window = max(1, pass_bits // len(components))
    for start in range(0, len(component_of), window):
        stop = start + window
        cones = [0] * len(components)
        for component_index in order:
            bits = 0
            for node in components[component_index]:
                if start <= node < stop:
                    bits |= 1 << (node - start)
            for neighbor_component in touched[component_index]:
                bits |= cones[neighbor_component]
            cones[component_index] = bits
            sizes[component_index] += bits.bit_count()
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
    # A component's count includes its own members, hence the node itself.
    dependency_sizes = _component_cone_sizes(
        components, component_of, dependencies, forward, pass_bits
    )
    dependency_cone_sizes = [
        dependency_sizes[component_of[node]] - 1 for node in range(node_count)
    ]
    dependent_sizes = _component_cone_sizes(
        components, component_of, dependents, backward, pass_bits
    )
    return ConeMetrics(
        dependent_counts=[len(nodes) for nodes in dependents],
        dependency_cone_sizes=dependency_cone_sizes,
        dependent_cone_sizes=[
            dependent_sizes[component_of[node]] - 1 for node in range(node_count)
        ],
    )
