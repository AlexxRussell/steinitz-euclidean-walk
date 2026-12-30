import Walk.LowerDefault
import Walk.Corners
import Walk.Edge
import Walk.PairEdge
import Walk.AngleEdge
import Walk.LowEdge
import Walk.ShortGram

-- Lower bounds (23 declarations)
#print axioms Steps.Parity.count_crossing
#print axioms Steps.Parity.blocks_crossing
#print axioms Steps.Parity.freeA_sq
#print axioms Steps.Parity.fixedA_sq
#print axioms Steps.Parity.imbalance
#print axioms Steps.Parity.free_unit
#print axioms Steps.Parity.free_total
#print axioms Steps.Parity.free_hit
#print axioms Steps.Parity.fixed_labels
#print axioms Steps.Parity.fixed_order
#print axioms Steps.Parity.fixed_unit
#print axioms Steps.Parity.fixed_total
#print axioms Steps.Parity.fixed_hit
#print axioms Steps.Parity.free_sq_limit
#print axioms Steps.Parity.fixed_sq_limit
#print axioms Steps.Parity.free_limit
#print axioms Steps.Parity.fixed_limit
#print axioms Steps.Parity.free_examples
#print axioms Steps.Parity.fixed_examples
#print axioms Steps.free_lower_bound
#print axioms Steps.prescribed_lower_bound
#print axioms Steps.free_epsilon
#print axioms Steps.prescribed_epsilon

-- Corners (4)
#print axioms Steps.Corners.opposite_face
#print axioms Steps.Corners.high_error
#print axioms Steps.Corners.changed_pair
#print axioms Steps.Corners.flip_threshold

-- Edge (4)
#print axioms Steps.Edge.root_interval
#print axioms Steps.Edge.quartic_chord
#print axioms Steps.Edge.large_case
#print axioms Steps.Edge.small_case

-- PairEdge (4)
#print axioms Steps.PairEdge.pair_rule
#print axioms Steps.PairEdge.large_case
#print axioms Steps.PairEdge.small_case
#print axioms Steps.PairEdge.exclusion

-- AngleEdge (3)
#print axioms Steps.AngleEdge.pair_rule
#print axioms Steps.AngleEdge.quartic
#print axioms Steps.AngleEdge.exclusion

-- LowEdge (6)
#print axioms Steps.LowEdge.pair_rule
#print axioms Steps.LowEdge.quartic
#print axioms Steps.LowEdge.exclusion
#print axioms Steps.LowEdge.exceptional
#print axioms Steps.LowEdge.average
#print axioms Steps.LowEdge.opposite

-- ShortGram (4)
#print axioms Steps.ShortGram.margin
#print axioms Steps.ShortGram.worst
#print axioms Steps.ShortGram.offdiag
#print axioms Steps.ShortGram.positive
