module

public import Veil
public import Examples.TLA.Paxos

/-! Paxos with 3 acceptors, 3 values and `maxBallot := 2`, which has 362,361 states, in three versions.
`lake build Veil Examples.TLA.Paxos && lake env lean Benchmarks/SetMask.lean` builds a checker for each and
prints their paths in this order. A checker runs until its input closes: `sleep 60 | <path>`. -/

open Veil

deriving instance Veil.FinEncodable for Paxos.Msg

-- 1. The messages as a sorted list, as in `Examples/TLA/Paxos.lean`
#mc_config Paxos {
  value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3), maxBallot := 2,
  MsgSet := OrdList _, AcceptorSet := OrdList _ } {} (seenSet := HAMTMapShard)

-- 2. The messages as bits, with the loops as they are written
set_option veil.modelChecker.setMasks false in
#mc_config Paxos {
  value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3), maxBallot := 2,
  MsgSet := WordSet _, AcceptorSet := WordSet _ } {} (seenSet := HAMTMapShard)

-- 3. The messages as bits, with the loops as masks
#mc_config Paxos {
  value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3), maxBallot := 2,
  MsgSet := WordSet _, AcceptorSet := WordSet _ } {} (seenSet := HAMTMapShard)
