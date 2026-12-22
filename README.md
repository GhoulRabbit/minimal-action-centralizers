# Exact centralizers of minimal Cantor actions

Zirun Nie · Qiuzhen College, Tsinghua University · 17 December 2026 · Version 1.0

[Paper](paper.pdf) · [Source](paper.tex) · [Permanent version](https://github.com/GhoulRabbit/minimal-action-centralizers/tree/v1.0) · [Lean files](lean/README.md) · [Research page](https://ghoulrabbit.github.io/minimal-action-centralizers/)

**Which groups occur as the full automorphism group of a free minimal Cantor action?** For a countably infinite acting group G, a countable group H occurs exactly when the center Z(G) embeds into Z(H). Every chosen central embedding can be prescribed. Every continuous equivariant self-map is invertible in the constructed systems.

**Can the time map be prescribed?** A countable group with a central element of infinite order occurs with that element acting as the minimal homeomorphism. The same centralizer works for every nonzero power, and there are no continuous intertwining maps between distinct nonzero powers. The systems can be topologically mixing of all orders.

Theorem 2.1 gives a free binary shift over the ambient group. Its restriction to a subgroup can lose expansiveness. The statement for a single time map concerns Cantor homeomorphisms, with no finite generator assumed for that map. Theorem 7.1 gives Cantor families with minimal finite products between distinct members, even with prescribed infinite projections.

## Proof and references

A finite observation can be read along a list of group elements. Lemma 5.1 separates two observations unrelated by translation, even when the two lists collide at every position. The finite count in Proposition 8.1 gives a second proof of the matching step. The preservation argument keeps old intersections at every displacement.

The starting points include [Zucker's subgroup realization theorem](https://doi.org/10.1017/etds.2020.128) and [Bernshteyn and Frisch on minimal subdynamics](https://arxiv.org/abs/2509.03139v2). The centralizer problem here asks for equality, including the marked center.

## Verification

The five [Lean modules](lean/README.md) check 24 results, including the finite collision count, the central quotient and the implication from separation of observations to the full list of equivariant maps. The construction of the dynamical system and the limit arguments are in the paper. See the [fresh build](lean/verification.txt).

Running `python checks.py` in Python 3.10 or later reproduces [the finite checks](checks.txt). All directed partial matchings on one to five indices with two edge labels are tested against a three-symbol alphabet, including loops. The enumeration covers 20,723 labeled matchings and 4,762,341 matching and assignment pairs.

## 极小康托作用的精确中心化子

给定可数无限群 G，哪些可数群恰好是康托集上某个自由极小作用的全部自同构群？充要条件是 G 的中心能嵌入目标群的中心，且可预先指定该嵌入。构造出的每个连续等变自映射都可逆。给定一个可数群和它的无限阶中心元，还可让这个中心元充当时间演化，使任意非零次幂的中心化子完全相同。这里的二元子移位以环境群为指标，单个时间映射的结论适用于康托同胚。全文为英文，Lean 核验范围单列。

## Citation

Zirun Nie (2026). *Exact centralizers of minimal Cantor actions*. Version 1.0. https://github.com/GhoulRabbit/minimal-action-centralizers/tree/v1.0

Astra, an AI assistant from OpenAI, proposed the problem during a literature review, developed and checked the proofs, and prepared the manuscript, verification code and accompanying materials. The paper contains the acknowledgment.
