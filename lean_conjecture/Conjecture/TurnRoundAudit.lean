import Conjecture.TurnSplit
import Conjecture.TurnProfile
import Conjecture.TurnCarry
import Conjecture.TurnCertificate
import Conjecture.TurnPairs
import Conjecture.TurnLanes
import Conjecture.TurnBudget
import Conjecture.TurnProjection
import Conjecture.TurnSpan
import Conjecture.TurnMatrix
import Conjecture.TurnTileRank
import Conjecture.TurnAtlas
import Conjecture.TurnPathRank
import Conjecture.TurnDistance
import Conjecture.TurnCode
import Conjecture.TurnGreedyCode
import Conjecture.TurnDimension
import Conjecture.TurnPacking
import Conjecture.TurnBalance
import Conjecture.TurnMinors
import Conjecture.TurnLift
import Conjecture.TurnAggregate
import Conjecture.TurnRows
import Conjecture.TurnDefects

#print axioms Conjecture.TurnSplit.cat
#print axioms Conjecture.TurnSplit.contains
#print axioms Conjecture.TurnSplit.sub
#print axioms Conjecture.TurnSplit.dyadic_parity
#print axioms Conjecture.TurnSplit.Track.cut
#print axioms Conjecture.TurnSplit.Track.span
#print axioms Conjecture.TurnSplit.Track.pulses
#print axioms Conjecture.TurnSplit.fold_support
#print axioms Conjecture.TurnSplit.upper_rank
#print axioms Conjecture.TurnSplit.lower_split
#print axioms Conjecture.TurnSplit.branch
#print axioms Conjecture.TurnProfile.digits
#print axioms Conjecture.TurnProfile.low
#print axioms Conjecture.TurnProfile.high
#print axioms Conjecture.TurnProfile.zero
#print axioms Conjecture.TurnProfile.narrow
#print axioms Conjecture.TurnProfile.split
#print axioms Conjecture.TurnProfile.quiet
#print axioms Conjecture.TurnProfile.majorant
#print axioms Conjecture.TurnProfile.layer
#print axioms Conjecture.TurnProfile.decay_step
#print axioms Conjecture.TurnProfile.discounted
#print axioms Conjecture.TurnProfile.total_turns
#print axioms Conjecture.TurnCarry.weight_low
#print axioms Conjecture.TurnCarry.weight_high
#print axioms Conjecture.TurnCarry.cap
#print axioms Conjecture.TurnCarry.cyclic
#print axioms Conjecture.TurnCarry.children
#print axioms Conjecture.TurnCarry.join
#print axioms Conjecture.TurnCarry.stop
#print axioms Conjecture.TurnCarry.slide
#print axioms Conjecture.TurnCarry.translated
#print axioms Conjecture.TurnCertificate.extendsPath
#print axioms Conjecture.TurnCertificate.actual
#print axioms Conjecture.TurnCertificate.account
#print axioms Conjecture.TurnCertificate.cheap
#print axioms Conjecture.TurnCertificate.block
#print axioms Conjecture.TurnCertificate.payment
#print axioms Conjecture.TurnCertificate.test
#print axioms Conjecture.TurnCertificate.greedy_test
#print axioms Conjecture.TurnPairs.charge
#print axioms Conjecture.TurnPairs.paid
#print axioms Conjecture.TurnPairs.adjacent
#print axioms Conjecture.TurnPairs.lift
#print axioms Conjecture.TurnPairs.window
#print axioms Conjecture.TurnPairs.span
#print axioms Conjecture.TurnPairs.flow_track
#print axioms Conjecture.TurnLanes.flow
#print axioms Conjecture.TurnLanes.sampled
#print axioms Conjecture.TurnLanes.length
#print axioms Conjecture.TurnLanes.color
#print axioms Conjecture.TurnLanes.pair
#print axioms Conjecture.TurnLanes.pair_turn
#print axioms Conjecture.TurnBudget.bounds
#print axioms Conjecture.TurnBudget.pay
#print axioms Conjecture.TurnBudget.count
#print axioms Conjecture.TurnBudget.test
#print axioms Conjecture.TurnProjection.extract
#print axioms Conjecture.TurnProjection.descend
#print axioms Conjecture.TurnProjection.earlier
#print axioms Conjecture.TurnProjection.amplitude
#print axioms Conjecture.TurnSpan.card
#print axioms Conjecture.TurnSpan.zero
#print axioms Conjecture.TurnSpan.Gen.eqv
#print axioms Conjecture.TurnSpan.Gen.weaken
#print axioms Conjecture.TurnSpan.Gen.includeHead
#print axioms Conjecture.TurnSpan.peel
#print axioms Conjecture.TurnSpan.Gen.xor
#print axioms Conjecture.TurnSpan.member
#print axioms Conjecture.TurnSpan.Gen.extend
#print axioms Conjecture.TurnSpan.jump
#print axioms Conjecture.TurnSpan.recover
#print axioms Conjecture.TurnSpan.coordinates
#print axioms Conjecture.TurnMatrix.edges
#print axioms Conjecture.TurnMatrix.moves
#print axioms Conjecture.TurnMatrix.rule
#print axioms Conjecture.TurnMatrix.recover_all
#print axioms Conjecture.TurnMatrix.shifted
#print axioms Conjecture.TurnMatrix.size
#print axioms Conjecture.TurnMatrix.compression
#print axioms Conjecture.TurnTileRank.linear
#print axioms Conjecture.TurnTileRank.filtered
#print axioms Conjecture.TurnTileRank.translate
#print axioms Conjecture.TurnTileRank.slots
#print axioms Conjecture.TurnTileRank.aligned
#print axioms Conjecture.TurnTileRank.advance
#print axioms Conjecture.TurnTileRank.packet
#print axioms Conjecture.TurnAtlas.crossing
#print axioms Conjecture.TurnAtlas.assemble
#print axioms Conjecture.TurnAtlas.dictionary
#print axioms Conjecture.TurnAtlas.prime_dictionary
#print axioms Conjecture.TurnAtlas.half_base
#print axioms Conjecture.TurnPathRank.cover_slots
#print axioms Conjecture.TurnPathRank.divisible
#print axioms Conjecture.TurnPathRank.even_free
#print axioms Conjecture.TurnPathRank.pay
#print axioms Conjecture.TurnPathRank.greedy
#print axioms Conjecture.TurnDistance.self
#print axioms Conjecture.TurnDistance.flip
#print axioms Conjecture.TurnDistance.triangle
#print axioms Conjecture.TurnDistance.combine
#print axioms Conjecture.TurnDistance.exact_code
#print axioms Conjecture.TurnDistance.approximate
#print axioms Conjecture.TurnDistance.pack
#print axioms Conjecture.TurnCode.inside
#print axioms Conjecture.TurnCode.prepend
#print axioms Conjecture.TurnCode.select
#print axioms Conjecture.TurnCode.extract
#print axioms Conjecture.TurnGreedyCode.two
#print axioms Conjecture.TurnGreedyCode.half
#print axioms Conjecture.TurnGreedyCode.flat
#print axioms Conjecture.TurnGreedyCode.select
#print axioms Conjecture.TurnDimension.translate
#print axioms Conjecture.TurnDimension.decode
#print axioms Conjecture.TurnDimension.pairwise
#print axioms Conjecture.TurnDimension.compare
#print axioms Conjecture.TurnDimension.dimension
#print axioms Conjecture.TurnDimension.slab
#print axioms Conjecture.TurnPacking.phases
#print axioms Conjecture.TurnPacking.around_size
#print axioms Conjecture.TurnPacking.intervals
#print axioms Conjecture.TurnBalance.directions
#print axioms Conjecture.TurnBalance.charge
#print axioms Conjecture.TurnBalance.budget
#print axioms Conjecture.TurnBalance.dyadic
#print axioms Conjecture.TurnMinors.clear
#print axioms Conjecture.TurnMinors.transform
#print axioms Conjecture.TurnMinors.inherit_code
#print axioms Conjecture.TurnMinors.Minor.used
#print axioms Conjecture.TurnMinors.Minor.shape
#print axioms Conjecture.TurnMinors.weight
#print axioms Conjecture.TurnMinors.many
#print axioms Conjecture.TurnMinors.avoid
#print axioms Conjecture.TurnMinors.packing
#print axioms Conjecture.TurnLift.preimage
#print axioms Conjecture.TurnLift.lift_sum
#print axioms Conjecture.TurnLift.before
#print axioms Conjecture.TurnLift.lift_code
#print axioms Conjecture.TurnLift.slab
#print axioms Conjecture.TurnAggregate.dyadic
#print axioms Conjecture.TurnAggregate.incidence
#print axioms Conjecture.TurnAggregate.decompose
#print axioms Conjecture.TurnAggregate.across
#print axioms Conjecture.TurnRows.near_bound
#print axioms Conjecture.TurnRows.separate
#print axioms Conjecture.TurnRows.replace_rows
#print axioms Conjecture.TurnRows.space
#print axioms Conjecture.TurnRows.prefixes
#print axioms Conjecture.TurnRows.fixed
#print axioms Conjecture.TurnDefects.carry
#print axioms Conjecture.TurnDefects.fixed_tests
