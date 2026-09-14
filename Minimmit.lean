import Minimmit.Basic
import Minimmit.Quorum
import Minimmit.Quorum.Tightness
import Minimmit.Protocol
import Minimmit.Axioms
import Minimmit.Consistency
import Minimmit.Liveness
import Minimmit.Responsiveness
import Minimmit.Leader

/-!
# Minimmit

Machine-checked formalization of the *Minimmit* consensus protocol
(arXiv:2508.10862, FC'26). See `docs/formalization-strategy.md` for the proof
discipline (`axiom` / hypothesis threading, never `sorry`) and the dependency
graph.

* `Minimmit.Basic` — core types: processors, views, blocks, messages, the
  M/L/nullification quorum thresholds, the abstract `Execution`.
* `Minimmit.Quorum` — quorum intersection over `Finset` cardinalities
  (Barrier 2), the engine behind Lemmas 5.2–5.4.
* `Minimmit.Quorum.Tightness` — necessity of `n ≥ 5f + 1`: quorum
  intersection holds unconditionally, and the binding constraint is the
  Lemma 5.9 nullify-counting step, which fails at `n = 5f`.
* `Minimmit.Protocol` — the abstract per-processor state-transition interface
  of Algorithm 1 (`StateView`, `VoteDiscipline`).
* `Minimmit.Axioms` — idealized cryptography axioms (Barrier 1).
* `Minimmit.Consistency` — safety: Lemma 5.1–5.4 and the §2
  log-level Consistency (`consistency_logs`).
* `Minimmit.Liveness` — liveness: Lemma 5.5–5.7.
* `Minimmit.Responsiveness` — optimistic responsiveness: Lemma 5.8–5.10.
* `Minimmit.Leader` — the concrete §4 round-robin schedule, discharging the
  `hrot`/`hrr` rotation hypotheses (round-robin forms of Lemmas 5.7/5.10).
-/
