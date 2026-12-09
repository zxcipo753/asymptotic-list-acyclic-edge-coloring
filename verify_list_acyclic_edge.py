#!/usr/bin/env python3
"""Finite checks for The asymptotic list acyclic edge coloring conjecture.

Python 3.8 or later. Standard library, one thread. Use --output - for JSON.
"""
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Qian Peng and Peiwei Wu
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

import argparse
import json
import math
import random
import sys
from collections import Counter, defaultdict, deque
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path


def incidences(count, members):
    incident = [[] for _ in range(count)]
    for factor, group in enumerate(members):
        for x in group:
            incident[x].append(factor)
    return incident


def forward_probabilities(members, cycles, incident, rounds, mu, target):
    """Tree recursions, with exact or floating arithmetic according to inputs."""
    willing, keep = {}, {}
    for time in range(1, rounds + 1):
        passed = {}
        for factor, group in enumerate(members):
            signals = {x: mu + sum(willing[x, factor, t] for t in range(1, time))
                       for x in group}
            for x in group:
                others = [signals[y] for y in group if y != x]
                if factor in cycles:
                    passed[x, factor] = 1 - math.prod(others)
                else:
                    passed[x, factor] = math.prod(1 - z for z in others)
        for x, factors in enumerate(incident):
            mass = mu * math.prod(passed[x, h] for h in factors)
            keep[x, time] = min(1, target / mass) if mass else 1
            for factor in factors:
                other_pass = math.prod(passed[x, h] for h in factors if h != factor)
                willing[x, factor, time] = mu * keep[x, time] * other_pass
    return keep, willing


def play_rounds(members, cycles, incident, raw, kept, rounds):
    """Run the tape-driven rule itself. Zero represents an infinite raw time."""
    selected, messages, failed_tests = {}, {}, {}
    for time in range(1, rounds + 1):
        signals = [sum((y, h) in messages or raw[y] == time for y in group)
                   for h, group in enumerate(members)]
        for x, factors in enumerate(incident):
            if raw[x] != time or not kept[x]:
                continue
            failed = {h for h in factors if signals[h] >= (len(members[h]) if h in cycles else 2)}
            failed_tests[x] = failed
            if not failed:
                selected[x] = time
            for h in factors:
                if not (failed - {h}):
                    messages[x, h] = time
    return selected, messages, failed_tests


def exact_tree_checks():
    # 0--4 and 5--6 share their respective jobs. 1--5 share an endpoint color.
    members = ((0, 4), (1, 5), (0, 1, 2, 3), (5, 6))
    cycles = {2}
    incident = incidences(7, members)
    mu, target = Fraction(1, 4), Fraction(3, 32)
    keep, expected = forward_probabilities(members, cycles, incident, 2, mu, target)
    endpoint_sizes = check_seven_assignment_host(members)
    choices = []
    denominator = 1
    for x in range(7):
        options = [(0, False, 1 - 2 * mu)]
        for time in (1, 2):
            coin = keep[x, time]
            assert 0 < coin <= 1
            options.extend(((time, True, mu * coin), (time, False, mu * (1 - coin))))
        scale = math.prod(weight.denominator for _, _, weight in options)
        choices.append([(t, b, int(weight * scale)) for t, b, weight in options])
        denominator *= scale

    selection, willingness = Counter(), Counter()
    actual_joint = Counter()
    pattern_weights = {3: Counter(), 4: Counter()}
    total = outcomes = 0
    for states in product(*choices):
        raw, kept, weights = zip(*states)
        weight = math.prod(weights)
        total += weight
        outcomes += 1
        selected, messages, failed = play_rounds(members, cycles, incident, raw, kept, 2)
        for x, time in selected.items():
            selection[x, time] += weight
        for (x, h), time in messages.items():
            willingness[x, h, time] += weight
        for h, group in enumerate(members):
            count = sum(x in selected for x in group)
            assert count <= (len(group) - 1 if h in cycles else 1)
        blank_left = all(x not in selected for x in members[0])
        blank_right = all(x not in selected for x in members[3])
        triple = 1 in selected and 3 in selected and blank_left
        # Removing the square leaves the endpoint-color factor at assignment 1.
        upper_left = raw[0] != 0 or blank_left
        three = (kept[1] and 1 not in failed[1], kept[3], upper_left)
        # In the four-center event assignment 1 also ignores child 5.
        four = (kept[1], kept[3], upper_left, raw[5] != 0 or blank_right)
        for upper, actual in ((three, triple), (four, triple and blank_right)):
            size = len(upper)
            assert not actual or all(upper)
            actual_joint[size] += weight * actual
            pattern_weights[size][upper] += weight

    assert outcomes == 5 ** 7 and total == denominator
    assert all(Fraction(selection[x, t], total) == target for x in range(7) for t in (1, 2))
    assert all(Fraction(willingness[key], total) == val for key, val in expected.items())
    for x in range(7):
        mass = 0
        for i in (1, 2):
            mass += selection[x, i]
            assert Fraction(mass, total) == i*target
    probabilities = {}
    for size, law in pattern_weights.items():
        assert sum(law.values()) == total
        marginals = [sum(weight for pattern, weight in law.items() if pattern[i])
                     for i in range(size)]
        assert all(0 < mass < total for mass in marginals)
        # Multiply the product-law identity by total ** size to use integers.
        scale = total ** (size - 1)
        for pattern in product((False, True), repeat=size):
            product_mass = math.prod(mass if present else total - mass
                                     for present, mass in zip(pattern, marginals))
            assert law[pattern] * scale == product_mass

        all_success = law[(True,) * size]
        assert 0 < actual_joint[size] <= all_success
        probabilities[str(size)] = {"actual": str(Fraction(actual_joint[size], total)),
                                    "relaxed": str(Fraction(all_success, total))}
    return {"outcomes": outcomes, "variable_endpoint_sizes": endpoint_sizes,
            "indicator_patterns": sum(2 ** size for size in pattern_weights),
            "selection_marginals": len(selection), "directed_message_probabilities": len(expected),
            "selection_mass_per_round": str(target), "joint_probabilities": probabilities}


def bipartite_factors(assignments):
    """All resources and distinct alternating squares, using opposite equal arms."""
    resources, by_color, by_edge = defaultdict(list), defaultdict(list), defaultdict(dict)
    for index, (u, v, color) in enumerate(assignments):
        resources[("job", u, v)].append(index)
        resources[("endpoint", u, color)].append(index)
        resources[("endpoint", v, color)].append(index)
        by_color[color].append((u, v, index))
        by_edge[u, v][color] = index
    members = [tuple(group) for group in resources.values()]
    first_cycle = len(members)
    for color, edges in sorted(by_color.items()):
        for (u, v, a), (x, y, b) in combinations(edges, 2):
            if u == x or v == y:
                continue
            first = by_edge.get((u, y))
            second = by_edge.get((x, v))
            if first and second:
                for other in sorted(first.keys() & second.keys()):
                    if other > color:
                        members.append((a, b, first[other], second[other]))
    return members, set(range(first_cycle, len(members)))


def assignments_on_short_cycles(count, members, cutoff):
    """Find cycles through the root by meeting two distinct first branches."""
    adjacency = [[] for _ in range(count + len(members))]
    for h, group in enumerate(members, count):
        adjacency[h] = group
        for x in group:
            adjacency[x].append(h)
    degrees = list(map(len, adjacency))
    queue = deque(u for u, degree in enumerate(degrees) if degree < 2)
    while queue:
        u = queue.popleft()
        for v in adjacency[u]:
            if degrees[v] >= 2:
                degrees[v] -= 1
                if degrees[v] == 1:
                    queue.append(v)
    core = {u: [v for v in adjacency[u] if degrees[v] >= 2]
            for u, degree in enumerate(degrees) if degree >= 2}

    def on_cycle(root):
        # In the graph minus root, find a short path between two of its neighbors.
        origins = {v: v for v in core[root]}
        distance = dict.fromkeys(origins, 1)
        queue = deque(origins)
        while queue:
            u = queue.popleft()
            depth = distance[u]
            for v in core[u]:
                if v == root:
                    continue
                if v in origins:
                    if origins[v] != origins[u] and depth + distance[v] + 1 <= cutoff:
                        return True
                elif depth < cutoff // 2:
                    origins[v] = origins[u]
                    distance[v] = depth + 1
                    queue.append(v)
        return False

    return {x for x in range(count) if x in core and on_cycle(x)}


def prune_bipartite_sample(sample, cutoff):
    members, _ = bipartite_factors(sample)
    removed = assignments_on_short_cycles(len(sample), members, cutoff)
    first = [assignment for i, assignment in enumerate(sample) if i not in removed]
    members, cycles = bipartite_factors(first)
    incident = incidences(len(first), members)
    cycle_cap = math.floor(4 * Fraction(6, 5) ** 3)  # mean job size 120/100
    marked = {x for x, factors in enumerate(incident)
              if sum(h in cycles for h in factors) > cycle_cap}
    for h, group in enumerate(members):
        if h not in cycles and len(group) > 5:
            marked.update(group)
    remaining = [assignment for i, assignment in enumerate(first) if i not in marked]
    members, cycles = bipartite_factors(remaining)
    incident = incidences(len(remaining), members)
    assert not assignments_on_short_cycles(len(remaining), members, cutoff)
    assert all(len(group) <= 5 for h, group in enumerate(members) if h not in cycles)
    assert all(sum(h in cycles for h in factors) <= cycle_cap for factors in incident)
    return remaining, members, cycles, incident


def audit_bipartite_output(chosen):
    """Check the colored graph independently of its assignment factors."""
    jobs, resources = set(), set()
    rows = defaultdict(dict)
    for u, v, color in chosen:
        assert (u, v) not in jobs
        assert (u, color) not in resources and (v, color) not in resources
        jobs.add((u, v))
        resources.update(((u, color), (v, color)))
        rows[u][v] = color
    for u, x in combinations(rows, 2):
        pairs = set()
        for v in rows[u].keys() & rows[x].keys():
            pair = (rows[u][v], rows[x][v])
            assert pair[::-1] not in pairs
            pairs.add(pair)



def incidence_rank(assignments):
    """Cycle rank of the induced resource and alternating-cycle incidence graph."""
    graph = defaultdict(set)
    at_vertex = defaultdict(list)

    def link(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for u, v, color in sorted(assignments):
        node = ("assignment", u, v, color)
        link(node, ("job", u, v))
        for end in (u, v):
            link(node, ("resource", end, color))
        at_vertex[u].append((v, color, node))
        at_vertex[v].append((u, color, node))

    def walk(start, vertex, visited, colors, edges):
        for neighbor, color, node in at_vertex[vertex]:
            if len(colors) == 1 and color == colors[0]:
                continue
            if len(colors) >= 2 and color != colors[len(colors) % 2]:
                continue
            if neighbor == start and len(edges) + 1 in (4, 6):
                cycle = frozenset(edges + [node])
                for member in cycle:
                    link(member, ("cycle", cycle))
            elif neighbor not in visited and len(edges) < 5:
                walk(start, neighbor, visited | {neighbor}, colors + [color], edges + [node])

    for start in at_vertex:
        walk(start, start, {start}, [], [])
    components = 0
    seen = set()
    for node in graph:
        if node in seen:
            continue
        components += 1
        stack = [node]
        seen.add(node)
        while stack:
            new = graph[stack.pop()] - seen
            seen.update(new)
            stack.extend(new)
    return sum(map(len, graph.values())) // 2 - len(graph) + components


def fresh_extension_checks():
    edges = {(0, 1), (1, 2), (2, 3), (0, 3)}
    grown = {(u, v, color) for u, v in edges for color in (0, 1)}
    base = incidence_rank(grown)
    assert base > 0
    ranks = []
    for extension in (
        {(0, 1, 2)}, {(0, 4, 0)},
        {(0, 5, 3), (5, 6, 0), (1, 6, 3)},
        {(0, 7, 4), (7, 8, 0), (8, 9, 4), (9, 10, 0), (1, 10, 4)},
    ):
        grown.update(extension)
        ranks.append(incidence_rank(grown))
        assert ranks[-1] == base
    reused = {(0, 11, 3), (11, 12, 0), (1, 12, 3)}
    reused_rank = incidence_rank(grown | reused)
    assert reused_rank > base
    return {"initial_rank": base, "fresh_extension_ranks": ranks, "reused_color_rank": reused_rank}


def check_seven_assignment_host(expected_groups):
    """Realize the exact law on a square and one pendant edge, with four-entry lists."""
    pins = [(0, 1, 0), (1, 2, 1), (2, 3, 0), (0, 3, 1),
            (0, 1, 2), (1, 4, 1), (1, 4, 3)]
    lists = defaultdict(set)
    for u, v, label in pins:
        lists[u, v].add(label)
    for i, labels in enumerate(lists.values()):
        labels.update(range(10 + 4 * i, 10 + 4 * i + 4 - len(labels)))
    assert all(len(labels) == 4 for labels in lists.values())
    sizes = {sum(vertex in job and c in labels for job, labels in lists.items())
             for vertex in range(5) for c in set.union(*lists.values())}
    assert sizes == {0, 1, 2}
    host = small_incidence(pins)
    groups = {frozenset(pins.index(x[1]) for x in neighbors)
              for factor, neighbors in host.items()
              if factor[0] != "assignment" and len(neighbors) > 1}
    assert groups == set(map(frozenset, expected_groups))
    assert all(shortest_cycle(host, x) is None for x in host)
    return sorted(sizes)


def sample_incidence_tree(rng):
    """Generate a finite tree with one job and two endpoint resources per assignment."""
    kinds = ["assignment"]
    adjacency = [[]]

    def attach(parent, kind):
        node = len(kinds)
        kinds.append(kind)
        adjacency.append([parent])
        adjacency[parent].append(node)
        return node

    active = deque([0])
    while active and len(kinds) < 245:
        x = active.popleft()
        for _ in range(rng.randint(2, 4)):
            neighbors = [kinds[h] for h in adjacency[x]]
            value = rng.random()
            if value < 0.35 and "job" not in neighbors:
                kind = "job"
            elif value < 0.70 and neighbors.count("endpoint") < 2:
                kind = "endpoint"
            else:
                kind = "cycle"
            h = attach(x, kind)
            children = rng.choice((3, 5)) if kind == "cycle" else rng.randint(1, 3)
            for _ in range(children):
                active.append(attach(h, "assignment"))
    for x in range(len(kinds)):
        if kinds[x] == "assignment":
            neighbors = [kinds[h] for h in adjacency[x]]
            if "job" not in neighbors:
                attach(x, "job")
            for _ in range(2 - neighbors.count("endpoint")):
                attach(x, "endpoint")
    return kinds, adjacency


def center_support(root, centers, kinds, adjacency, radius):
    parent = {root: None}
    distance = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        if distance[u] < 2 * radius:
            for v in adjacency[u]:
                if v not in parent:
                    parent[v] = u
                    distance[v] = distance[u] + 1
                    queue.append(v)

    cuts, raw_only = set(), set()
    for target in centers:
        if target == root or target not in parent:
            continue
        first, second = target, None
        while parent[first] != root:
            first, second = parent[first], first
        if kinds[root] == "job":
            assert kinds[first] == "assignment"
            cuts.add((root, first))
            raw_only.add(first)
        elif kinds[first] == "cycle":
            cuts.add((root, first))
        else:
            assert second is not None and kinds[second] == "assignment"
            cuts.add((first, second))

    # Count an assignment even if its raw time is the only tape entry read.
    tapes = set(raw_only)
    queue.append(root)
    while queue:
        u = queue.popleft()
        if kinds[u] == "assignment":
            tapes.add(u)
        if distance[u] < radius:
            for v in adjacency[u]:
                if parent.get(v) == u and (u, v) not in cuts:
                    queue.append(v)
    return tapes, distance


def tree_support_checks():
    rng = random.Random(12345)
    radius = 4
    cases = Counter()
    for _ in range(300):
        kinds, adj = sample_incidence_tree(rng)
        assignments = [x for x, kind in enumerate(kinds) if kind == "assignment"]
        jobs = [x for x, kind in enumerate(kinds) if kind == "job"]
        rng.shuffle(assignments)
        rng.shuffle(jobs)
        centers, resources = [], set()
        for x in assignments:
            incident_resources = {h for h in adj[x] if kinds[h] != "cycle"}
            if incident_resources.isdisjoint(resources) and rng.random() < 0.30:
                centers.append(x)
                resources.update(incident_resources)
                if len(centers) == 8:
                    break
        blanks = [e for e in jobs if e not in resources and rng.random() < 0.35][:6]
        centers.extend(blanks)
        assert len(centers) >= 2
        supports = {c: center_support(c, centers, kinds, adj, radius) for c in centers}
        for x, y in combinations(centers, 2):
            tapes, distances = supports[x]
            assert tapes.isdisjoint(supports[y][0])
            name = "-".join(sorted((kinds[x], kinds[y])))
            distance = distances.get(y)
            group = "far" if distance is None else str(distance)
            cases[name + "/" + group] += 1
    for name, closest in (("assignment-assignment", 2), ("assignment-job", 3), ("job-job", 4)):
        assert cases[name + "/" + str(closest)] > 0
        assert cases[name + "/" + str(closest + 2)] > 0 and cases[name + "/far"] > 0
    return {"seed": 12345, "trees": 300, "radius": radius, "center_pairs": sum(cases.values()),
            "pairs_by_type_and_distance": dict(cases)}


def small_incidence(assignments):
    """Construct the induced resource and rank-four incidence graph directly."""
    graph = defaultdict(set)
    assignments = sorted(assignments)

    def link(x, factor):
        node = ("assignment", x)
        graph[node].add(factor)
        graph[factor].add(node)

    for x in assignments:
        u, v, color = x
        link(x, ("job", u, v))
        link(x, ("endpoint", u, color))
        link(x, ("endpoint", v, color))
    # Opposite edges of a square carry distinct jobs with the same label.
    by_color = defaultdict(list)
    at_job = defaultdict(set)
    for u, v, color in assignments:
        at_job[u, v].add(color)
        by_color[color].append((u, v))
    for color, jobs in by_color.items():
        for (u, v), (w, z) in combinations(jobs, 2):
            if len({u, v, w, z}) != 4:
                continue
            for end1, end2 in ((w, z), (z, w)):
                left = tuple(sorted((u, end1)))
                right = tuple(sorted((v, end2)))
                for other in at_job[left] & at_job[right]:
                    if other <= color:
                        continue
                    members = tuple(sorted(((u, v, color), (w, z, color),
                                            left + (other,), right + (other,))))
                    for x in members:
                        link(x, ("cycle", members))
    return graph


def distances(graph, start, omit=None, radius=None):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        if radius is not None and dist[u] >= radius:
            continue
        for v in graph.get(u, ()):
            if v != omit and v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def shortest_cycle(graph, root):
    neighbors = list(graph.get(root, ()))
    lengths = []
    for i, v in enumerate(neighbors):
        dist = distances(graph, v, omit=root)
        lengths.extend(2 + dist[w] for w in neighbors[i+1:] if w in dist)
    return min(lengths, default=None)


def virtual_inspection():
    root = (0, 1, 0)
    real = {(0, 2, 1), (2, 3, 0), (1, 3, 1), (2, 4, 1), (3, 4, 1)}
    aux = small_incidence(real | {root})
    factor, = [f for f in aux["assignment", root] if f[0] == "cycle"]
    assert shortest_cycle(aux, ("assignment", root)) is None
    length = shortest_cycle(aux, factor)
    assert length == 8
    children = [v for v in aux[factor] if v != ("assignment", root)]
    live = small_incidence(real)
    connected = sum(y in distances(live, x) for x, y in combinations(children, 2))
    assert connected == 1

    # Two virtual roots share one job. Give each two endpoints and two square
    # factors. Supply private second entries at real jobs to make nontrivial tapes.
    tests = [(0, 1, c) for c in (100, 101)]
    real = set()
    for i, (_, _, c) in enumerate(tests):
        v = 10 + 10 * i
        real.update(((0, v, c), (1, v + 1, c)))
        for j in range(2):
            x, y, b = v + 2 + 2 * j, v + 3 + 2 * j, 200 + 2 * i + j
            real.update(((0, x, b), (x, y, c), (1, y, b)))
    for i, (u, v, _) in enumerate(sorted(real)):
        real.add((u, v, 300 + i))
    live = small_incidence(real)
    aux = small_incidence(real | set(tests))
    groups = []
    radius = 8
    for test in tests:
        node = ("assignment", test)
        assert shortest_cycle(aux, node) is None
        for f in aux[node]:
            if f[0] == "job":
                continue
            if f[0] == "endpoint":
                tapes = {z for z in distances(live, f, radius=radius+1)
                         if z[0] == "assignment"}
                groups.append((test, f, tapes))
            else:
                assert shortest_cycle(aux, f) is None
                for child in aux[f] - {node}:
                    tapes = {z for z in distances(live, child, radius=radius)
                             if z[0] == "assignment"}
                    groups.append((test, f, tapes))
    cases = Counter()
    for (x, f, left), (y, h, right) in combinations(groups, 2):
        assert left and right and left.isdisjoint(right)
        if x != y:
            name = "distinct_roots"
        elif f == h:
            name = "same_cycle_children"
        elif f[0] == h[0]:
            name = "two_endpoints" if f[0] == "endpoint" else "distinct_cycle_children"
        else:
            name = "endpoint_and_cycle"
        cases[name] += 1
    assert len(cases) == 5
    # Returning to the common job before reaching another virtual root.
    bridged = small_incidence(real | set(tests) | {(0, 10, 77), (0, 1, 77)})
    first_visit_length = shortest_cycle(bridged, ("assignment", tests[0]))
    assert first_visit_length == 8
    return {"defect_vertices": 5, "cycle_through_factor": length,
            "cycle_through_virtual_root": None, "connected_real_child_pairs": connected,
            "first_return_to_job_cycle": first_visit_length, "disjoint_pairs": dict(cases)}


def alternative_routes():
    splits = {}
    for size in (4, 6, 8, 12):
        universe = 3 * size
        count = 0
        for first in range(universe + 1):
            for second in range(universe - first + 1):
                third = universe - first - second
                assert max(first, second, third) >= size
                count += 1
        assert count == math.comb(universe + 2, 2)
        splits[str(size)] = count
    fans = {}
    for degree in (4, 8, 16):
        menu = set(range(3 * degree // 2))
        arms = set(range(degree - 1))
        available = sorted(menu - arms)
        paths = [(i, available[i % len(available)], i) for i in sorted(arms)]
        for left, right in combinations(paths, 2):
            assert len(set(left + right)) >= 3
        safe = [c for c in available if all(len(set(path + (c,))) >= 3 for path in paths)]
        assert not safe
        fans[str(degree)] = {"available": len(available), "safe": len(safe)}
    incident_checks = additive_checks = flag_checks = 0
    for degree in (8, 64, 1024):
        for surplus in (Fraction(1, 10), Fraction(1, 4)):
            q = (1 + surplus) * degree
            for u in (Fraction(1, 1000), Fraction(1, 8), Fraction(1)):
                upper = 1 / (1 - u * (1 - degree / q))
                omega = (1 + upper) / 2
                assert omega * (1 - u + u * degree / q) < 1
                risk = 2 * (degree - 1) * omega**2 * (2*u-u*u) / q
                assert risk > omega - 1
                incident_checks += 1
                for ratio in (1, 2, 10):
                    assert omega * (1 - u + ratio * u) >= omega > 1
                    additive_checks += 1
            t = surplus / (8 * (1 + surplus))
            c = t*t/2
            u = c/64
            omega = 1+u/2
            assert q*(1-t)**2 >= (1+3*surplus/4)*degree
            assert max(omega*(1-u), omega*u/c) <= 1-u/2
            assert 2*omega**2*u*u/c < u/8
            flag_checks += 1
    return {"partition_size_triples": splits, "square_fans": fans,
            "incident_budget_cases": incident_checks, "additive_cases": additive_checks,
            "vertex_flag_cases": flag_checks}


def graph_cycles(left_size, right_size):
    jobs = [(u, v) for u in range(left_size)
            for v in range(left_size, left_size + right_size)]
    ids = {job: i for i, job in enumerate(jobs)}
    cycles = set()
    for n in range(2, min(left_size, right_size) + 1):
        for left in permutations(range(left_size), n):
            for right in permutations(range(left_size, left_size + right_size), n):
                path = []
                for i in range(n):
                    path.extend([ids[left[i], right[i]], ids[left[(i+1) % n], right[i]]])
                cycles.add(min(tuple(p[j:] + p[:j]) for p in (path, path[::-1])
                               for j in range(len(p))))
    return jobs, sorted(cycles)


def available(jobs, kept, colors, universe):
    used = defaultdict(set)
    for i in kept:
        for u in jobs[i]:
            used[u].add(colors[i])
    return [sorted(set(universe) - used[u] - used[v]) for u, v in jobs]


def rooted_counts(root, cycles, kept, old, menus, labels):
    counts = Counter()
    for cycle in cycles:
        if root not in cycle:
            continue
        holes = sum(i not in kept for i in cycle)
        if holes < 2:
            continue
        start = cycle.index(root)
        for a, b in product(menus[root], labels):
            if a == b:
                continue
            for pos, i in enumerate(cycle):
                required = (a, b)[(pos-start) % 2]
                allowed = old[i] == required if i in kept else required in menus[i]
                if not allowed:
                    break
            else:
                counts[holes, a, b] += 1
    return counts


def two_hole_checks():
    jobs, cycles = graph_cycles(2, 3)
    old = [0, 1, 2, 1, 2, 0]
    labels = range(5)
    cases = distinct_roots = 0
    for keep in product((False, True), repeat=len(jobs)):
        kept = {i for i, keep_it in enumerate(keep) if keep_it}
        menus = available(jobs, kept, old, labels)
        for root in set(range(6)) - kept:
            multiplicity = sum(root in cycle and len(set(cycle)-kept) == 2 for cycle in cycles)
            if not multiplicity:
                continue
            counts = rooted_counts(root, cycles, kept, old, menus, labels)
            assert all(n == 1 for (m, a, b), n in counts.items() if m == 2)
            cases += multiplicity
            distinct_roots += 1
    assert cases == 144
    return {"subcolorings": 2**len(jobs), "simple_cycles": len(cycles),
            "rooted_cycle_incidences": cases, "distinct_subcoloring_root_tests": distinct_roots}


def many_hole_checks():
    jobs, cycles = graph_cycles(3, 3)
    old = [(u+v) % 3 for u, v in jobs]
    labels = range(15)
    rng = random.Random(73)
    pairs = aggregate = 0
    for _ in range(150):
        kept = set(rng.sample(range(9), rng.randrange(9)))
        menus = [set(rng.sample(legal, 3)) for legal in available(jobs, kept, old, labels)]
        r = max(sum(i not in kept and v in e for i, e in enumerate(jobs)) for v in range(6))
        for root in set(range(9))-kept:
            counts = rooted_counts(root, cycles, kept, old, menus, labels)
            for (m, a, b), n in counts.items():
                assert n <= r**(m-2)
                pairs += 1
            for m in range(3, 7):
                total = sum(n for (holes, a, b), n in counts.items() if holes == m)
                assert total <= (3*3+3**2) * r**(m-2)
                aggregate += 1
    assert (len(cycles), pairs, aggregate) == (15, 573, 2992)
    return {"seed": 73, "partial_colorings": 150, "simple_cycles": len(cycles),
            "positive_fixed_pair_counts": pairs, "aggregate_bounds": aggregate}


def dyadic_exponent(value):
    """Smallest nonnegative m with 2**m >= value, using integers only."""
    assert value >= 1
    m = max(0, value.numerator.bit_length() - value.denominator.bit_length())
    return m + (value.denominator << m < value.numerator)


def even_cutoff(start, predicate):
    half = start // 2
    if predicate(start):
        return start
    lo, hi = half, 2 * half
    while not predicate(2 * hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if predicate(2 * mid):
            hi = mid
        else:
            lo = mid
    assert predicate(2 * hi) and not predicate(2 * (hi - 1))
    return 2 * hi


def parameter_table():
    """Rational inequality tests. Exponential-sized calendars stay in exponent form."""
    rows = {}
    for surplus in map(Fraction, ("1", "1/2", "1/4", "1/10", "1/100")):
        alpha = 1 + min(surplus / 2, Fraction(1, 4))
        a, rho = 1 - 1/alpha, (1 + 1/alpha)/2
        assert 0 < 1/alpha < rho < 1
        exponent = -10/(alpha-1)
        assert exponent.denominator == 1
        with localcontext() as ctx:
            ctx.prec = 44
            # Decimal.exp is correctly rounded. Enclose it by outward neighbors.
            val = Decimal(exponent.numerator).exp()
            lower = (a/2)**2 * Fraction(val.next_minus())
            upper = (a/2)**2 * Fraction(val.next_plus())

            def scientific(x):
                return format(Decimal(x.numerator) / Decimal(x.denominator), ".15E")

            assert lower < upper and scientific(lower) == scientific(upper)
            s = lower/64
            cx = 100/(1-rho)
            r0 = s*s/(100000*(1+cx))
            b0 = s*s/256

            def power_upper(n):
                # rho**n <= exp(-(1-rho)n) <= 2**(-floor((1-rho)n)).
                return Fraction(1, 1 << math.floor((1-rho)*n))

            def long_tail(j):
                return 4*power_upper(j-2)*(j/(1-rho) + rho/(1-rho)**2)

            h = even_cutoff(6, lambda j: long_tail(j) < b0/40)
            ch = 10 + 4*(h*(h+1)//2 - 6)
            gamma, z = r0/8, r0/32
            limit = min(s/(64*40), b0/40)
            eta = limit/(4*ch)

            def short_tail(j):
                tail = power_upper(j)/(1-rho)
                return (4*power_upper(j-1)/(1-rho) < s/20 and 4*tail < z/20
                        and ch*(eta + 8*tail) < limit/2)

            g = even_cutoff(h, short_tail)
            xi = min(Fraction(1, 16), gamma/32, eta/32)
            zeta, tau = xi/8, 1-xi
            assert 0 < xi < min(Fraction(1, 8), gamma/16, eta/16)
            assert tau/alpha < rho and 1-(1-zeta)*tau < 2*xi < eta
            assert (1+zeta)*tau+xi/4 <= 1-xi/2

            # S = sum 2**(j-1) for even j in [4,g). Store log2 K, not K.
            rank_sum, rem = divmod((1 << (g-1))-8, 3)
            assert rem == 0 and rank_sum > 0
            ell = dyadic_exponent(2/xi)
            log_k = 3*ell + 16*rank_sum
            log_r = 2*log_k + ell + 4
            assert Fraction(1 << ell) >= 2/xi
            assert log_k - 3*ell >= 16*rank_sum  # e < 4
            # Both K/R and K**2/R <= 2**(-ell-4).
            assert log_r-log_k >= ell+4 and log_r-2*log_k >= ell+4
            ratio = Fraction(1, 1 << (ell+4))
            assert ratio <= Fraction(1, 4) and ratio*((1+zeta)+(1+zeta)**2/2) <= xi/4
            # T'+4=20R+74. Compare polynomials coefficientwise for R>0.
            # theta=1/(16(A+1)) since A+1 >= 4(B+1). Verify
            # 3[B(A+1)+A(B+1)] < 16(A+1)(B+1), i.e. B*nu+A*theta < 1/3.
            A = (740*(g+2), 200*(g+2))
            B = (74*(g+1), 20*(g+1))
            A1, B1 = (A[0]+1, A[1]), (B[0]+1, B[1])
            assert all(x >= 4*y for x, y in zip(A1, B1))

            def multiply(v, w):
                return (v[0]*w[0], v[0]*w[1]+v[1]*w[0], v[1]*w[1])

            products = zip(multiply(B, A1), multiply(A, B1), multiply(A1, B1))
            assert all(3*(x+y) < 16*z0 for x, y, z0 in products)
            # The real girth cutoff exceeds 2(3t+1)+1. Both virtual closures fit T'.
            for left, right in [((27, 12), (50, 20)), ((16, 4), (70, 20))]:
                assert all(x < y for x, y in zip(left, right))

            # Exhibit integer rounding and absorption of 402k**2 for this budget.
            # This D tests these inequalities alone, independently of nibble onset.
            m = max(256, 2*dyadic_exponent(1/r0), 2*math.isqrt(g)+4)
            degree = 1 << m
            q = math.ceil(s*degree)
            assert math.ceil(alpha*degree) <= math.floor((1+surplus)*degree)
            assert s*degree <= q <= 3*s*degree and m*m//4 >= g
            assert (gamma+2*z)*degree + 402*(100*m**3+1)**2 <= r0*degree
            ratio_rq = 2*r0/s
            terms = [8*r0/s, Fraction(1, 16), 8*r0*cx/(s*s)+Fraction(1, 32),
                     4*(1+1/s)*ratio_rq/(1-ratio_rq)]
            total = sum(terms)
            assert 0 < ratio_rq < 1 and total < Fraction(95, 1000) < Fraction(1, 10) < 1
            # For log D >= max(5,C), 8L+C <= 10(log D)^2. log(10)>2.
            assert 8*(5**2+2)+5 <= 10*5**2 and 100*2 > 10
            rows[str(surplus)] = {
                "alpha": str(alpha), "rho": str(rho), "h_alpha": scientific(lower),
                "s": scientific(s), "r0": scientific(r0), "b0": scientific(b0),
                "h": h, "C_h": ch, "eta": scientific(eta), "g": g,
                "log2_K_bit_length": log_k.bit_length(), "log2_R_bit_length": log_r.bit_length(),
                "rounding_example_log2_D": m, "rounding_example_q_bits": q.bit_length(),
                "charge_terms": [scientific(x) for x in terms], "charge_sum": scientific(total),
            }
    return {"surplus_values": len(rows), "examples": rows,
            "lll_ball_coefficient": 4, "lll_dependency_coefficient": 8,
            "moment_coefficient": 100, "charge_upper_bound": "0.095"}


def correspondence_checks():
    components = {}
    for q in (4, 8, 16):
        graph = defaultdict(set)
        for i, c in product(range(4), range(q)):
            x, y = (i, c), ((i+1) % 4, (c + (i == 3)) % q)
            graph[x].add(y)
            graph[y].add(x)
        covered = distances(graph, (0, 0))
        assert len(covered) == 4*q and all(len(neighbors) == 2 for neighbors in graph.values())
        components[str(q)] = 1
        for repeated in (False, True):
            lists = [set(range((i % 2 if repeated else i)*q,
                               (1 + (i % 2 if repeated else i))*q)) for i in range(4)]
            assert all(lists[i].isdisjoint(lists[(i+1) % 4]) for i in range(4))
            assert bool(lists[0] & lists[2]) == bool(lists[1] & lists[3]) == repeated

    patterns = 0
    for degree in range(3, 9):
        for bits in product((False, True), repeat=degree):
            sampled = [i for i in range(degree) if bits[i]]
            binary = [pair for pair in combinations(range(len(sampled)), 2)]
            removed = assignments_on_short_cycles(len(sampled), binary, 6)
            expected = set(range(len(sampled))) if len(sampled) >= 3 else set()
            assert removed == expected
            patterns += 1

    rng = random.Random(113)
    star = {}
    for degree in (64, 256, 1024):
        q, d = 5*degree//4, math.isqrt(degree)
        p = Fraction(d, q)
        rate = (1-p)**(degree-1)+(degree-1)*p*(1-p)**(degree-2)
        union = q*p*rate
        sampled = surviving = 0
        for _ in range(q):
            if rng.random() < float(p):
                sampled += 1
                others = sum(rng.random() < float(p) for _ in range(degree-1))
                surviving += others < 2
        star[str(degree)] = {"sampled_at_root": sampled, "surviving_at_root": surviving,
                             "expected_survivors_upper_bound": format(float(union), ".9g")}
    assert union < Fraction(1, 1000000) and sampled > 0 and surviving == 0

    branches = {}
    for degree in (3, 4, 6):
        # One fixed two-edge seed, followed by three full levels of children.
        edges = [(0, 1, 1), (1, 2, 2)]
        paths = [(0, 1)]
        next_vertex = 3
        for level in range(3, 6):
            new_paths = []
            for path in paths:
                parent = edges[path[-1]][1]
                for _ in range(degree-1):
                    new_paths.append(path + (len(edges),))
                    edges.append((parent, next_vertex, level))
                    next_vertex += 1
            paths = new_paths

        def shift(i, j):
            u, v, di = edges[i]
            w, z, dj = edges[j]
            return int(not ({u, v}.isdisjoint({w, z}) and (di-dj) % 2 == 0))

        for path in paths:
            for i, j in combinations(path, 2):
                assert (shift(i, j) == 0) == ((edges[i][2]-edges[j][2]) % 2 == 0)
        for i, j in combinations(range(len(edges)), 2):
            if not set(edges[i][:2]).isdisjoint(edges[j][:2]):
                assert shift(i, j) != 0
        # Two distinct siblings match the same seed yet fail to match one another.
        assert shift(0, 2) == shift(0, 3) == 0 and shift(2, 3) != 0
        assert len(paths) == (degree-1)**3
        branches[str(degree)] = {"extensions_per_step": degree-1, "depth_five_paths": len(paths)}
    return {"twisted_square_components": components, "binary_star_subsets": patterns,
            "star_examples": star, "nonflat_trees": branches}


def geometry_checks():
    matching = fixed_end = starting = 0
    for n in range(2, 15):
        for parity in (0, 1):
            eligible = range(parity, n, 2)
            for b in range(1, len(eligible)+1):
                for pins in combinations(eligible, b):
                    named = {u for i in pins for u in (i, i+1)}
                    assert n+1-len(named) == n-2*b+1
                    starting += 1
                    gaps = [pins[0]] + [v-u-1 for u, v in zip(pins, pins[1:])] + [n-1-pins[-1]]
                    positive = sum(gap > 0 for gap in gaps)
                    assert positive >= max(1, b-1)
                    assert n+1-len(named | {0, n}) == n-b-positive
                    fixed_end += 1
                    if n >= 4 and n % 2 == 0:
                        circle_named = {u % n for u in named}
                        assert n-len(circle_named) == n-2*b
                        matching += 1
    return {"rooted_path_pin_patterns": starting, "fixed_end_patterns": fixed_end,
            "cyclic_matching_patterns": matching}


def alternating_components(chosen):
    """Enumerate two-color components containing both labels, starting at a turn."""
    at = defaultdict(dict)
    for u, v, c in chosen:
        at[u][c] = v
        at[v][c] = u
    seen = set()
    for v, incident in at.items():
        for a, b in combinations(sorted(incident), 2):
            if (v, a, b) in seen:
                continue
            vertices, jobs = {v}, set()
            queue = [v]
            while queue:
                u = queue.pop()
                for c in (a, b):
                    w = at[u].get(c)
                    if w is None:
                        continue
                    jobs.add((min(u, w), max(u, w), c))
                    if w not in vertices:
                        vertices.add(w)
                        queue.append(w)
            seen.update((u, a, b) for u in vertices)
            yield jobs, len(vertices) == len(jobs)


def full_deletion(chosen, g, cutoff):
    marked = set()
    for jobs, cycle in alternating_components(chosen):
        n = len(jobs)
        if (cycle and g <= n <= cutoff) or n >= cutoff + int(cycle):
            marked.update(jobs)
    surviving = set(chosen) - marked
    for jobs, cycle in alternating_components(surviving):
        assert not cycle and len(jobs) < cutoff
    return marked, surviving


def inspect_sample_menus(chosen, lists):
    """Compare direct three-edge paths with the two forced arms at sampled jobs."""
    colors = {(u, v): c for u, v, c in chosen}
    neighbors = defaultdict(dict)
    for u, v, c in chosen:
        neighbors[u][c] = v
        neighbors[v][c] = u
    sizes = []
    for u, v in list(lists)[::197]:
        usable = {c for c in lists[u, v]
                  if neighbors[u].get(c, v) == v and neighbors[v].get(c, u) == u}
        blocked = set()
        for b in neighbors[u].keys() & neighbors[v].keys():
            x, y = neighbors[u][b], neighbors[v][b]
            if x != v and y != u and (y, x) in colors:
                blocked.add(colors[y, x])
        direct = {middle for (y, x), middle in colors.items()
                  if y != u and x != v and (u, x) in colors and (y, v) in colors
                  and colors[u, x] == colors[y, v]}
        assert direct == blocked
        sizes.append((len(usable), len(usable - blocked)))
    return {"inspected_jobs": len(sizes), "minimum_available": min(x for x, _ in sizes),
            "minimum_square_safe": min(y for _, y in sizes)}


def bipartite_trials():
    side, size, universe, rounds = 80, 120, 360, 3
    rng = random.Random(2027)
    palette = tuple(range(universe))
    lists = {(u, v): rng.sample(palette, size) for u in range(side)
             for v in range(side, 2*side)}
    resource_size = Counter((v, c) for edge, colors in lists.items() for v in edge for c in colors)
    maximum_size = max(resource_size.values())
    assert maximum_size < side
    del resource_size
    rate, mu, target = .01, .12, .042
    samples = []
    for _ in range(3):
        sample = [(u, v, c) for (u, v), colors in lists.items() for c in colors
                  if rng.random() < rate]
        times, marks = {}, {}
        for x in sample:
            draw = rng.random()
            times[x] = int(draw/mu)+1 if draw < rounds*mu else 0
            marks[x] = rng.random()
        trial = {}
        for cutoff in (6, 130):
            remaining, factors, cycles, incident = prune_bipartite_sample(sample, cutoff)
            keep, _ = forward_probabilities(factors, cycles, incident, rounds, mu, target)
            raw = [times[x] for x in remaining]
            coins = [bool(t) and marks[x] < keep[i, t]
                     for i, (x, t) in enumerate(zip(remaining, raw))]
            selected, _, _ = play_rounds(factors, cycles, incident, raw, coins, rounds)
            chosen = [remaining[i] for i in selected]
            assert chosen and all(c in lists[u, v] for u, v, c in chosen)
            audit_bipartite_output(chosen)
            deleted, surviving = full_deletion(chosen, 6, 20)
            trial[str(cutoff)] = {"retained": len(remaining), "square_factors": len(cycles),
                                  "selected": len(chosen), "erased": len(deleted),
                                  "surviving": len(surviving),
                                  "inspection": inspect_sample_menus(chosen, lists)}
        samples.append(trial)
    return {"graph": "K_80,80", "rounds": rounds, "seed": 2027, "list_size": size,
            "universe_size": universe, "sampling_probability": rate, "raw_mass_per_round": mu,
            "target_mass_per_round": target, "maximum_input_endpoint_size": maximum_size,
            "resource_cap": 5, "square_cap": 6, "trials": samples}


def deletion_example():
    # Two erased six-cycles share a colored pin, away from the second square's
    # opposite blank. A third square has an initially vacant opposite job.
    cycle1 = {(0, 1, 10), (1, 2, 11), (2, 3, 10), (3, 4, 11), (4, 5, 10), (0, 5, 11)}
    walk = [(9, 10, 12), (10, 11, 10), (2, 11, 12), (2, 3, 10), (3, 8, 12), (8, 9, 10)]
    cycle2 = set(walk)
    old = [{(0, 20, 1), (1, 21, 1)}, {(9, 20, 2), (10, 21, 2)},
           {(12, 20, 3), (13, 21, 3)}]
    arms = set.union(*old)
    vacancies = {(12, 13)}
    path = {(30+i, 31+i, 6+i % 2) for i in range(11)}
    colored = cycle1 | cycle2 | arms | path
    deleted, alive = full_deletion(colored, 6, 8)
    assert deleted == cycle1 | cycle2 | path and alive == arms
    prior_vertices = {v for edge in (cycle1 | old[0]) for v in edge[:2]}
    assert prior_vertices.isdisjoint(walk[0][:2])
    stop = next(i for i, assignment in enumerate(walk) if assignment in cycle1)
    prefix = set(walk[:stop])
    assert stop == 3 and walk[stop] == (2, 3, 10) and prefix.isdisjoint(cycle1)
    assert all(a.isdisjoint(b) for a, b in combinations(old, 2))
    assert all(part.isdisjoint(witness) for part in old for witness in (cycle1, cycle2))
    assert all(edge[:2] not in vacancies for edge in colored)
    return {"distinct_cycle_edges_erased": len(cycle1 | cycle2),
            "long_path_edges_erased": len(path), "surviving_arms": len(alive),
            "new_assignments_before_shared_pin": stop, "initially_vacant_opposite_jobs": len(vacancies)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", default=str(Path(__file__).with_name("verification_summary.json")),
                        help="JSON destination; '-' writes to standard output")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Assertions must be enabled. Run without -O and PYTHONOPTIMIZE.")
    checks = {
        "exact_selection": exact_tree_checks, "virtual_inspection": virtual_inspection,
        "fresh_attachments": fresh_extension_checks, "branch_supports": tree_support_checks,
        "parameters": parameter_table, "pin_geometry": geometry_checks,
        "alternative_routes": alternative_routes, "two_blank_uniqueness": two_hole_checks,
        "cycle_charges": many_hole_checks, "full_deletion": deletion_example,
        "correspondence": correspondence_checks, "variable_list_samples": bipartite_trials,
    }
    results = {name: check() for name, check in checks.items()}
    report = {"status": "passed", "check_groups": len(results), "checks": results}
    payload = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.output == "-":
        sys.stdout.write(payload)
    else:
        Path(args.output).write_bytes(payload.encode("utf-8"))
        print("All {} check groups passed. Wrote {}.".format(len(results), Path(args.output).name))


if __name__ == "__main__":
    main()

