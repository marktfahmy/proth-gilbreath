import Conjecture.BirthSpacing
import Conjecture.BirthPeriod
import Conjecture.GridTest
import Conjecture.DivisorGrid
import Conjecture.StripPotential
import Conjecture.StripCensus
import Conjecture.EastService
import Conjecture.EastDepth
import Conjecture.EastEnergy
import Conjecture.SparseForecast
import Conjecture.SiblingCensus
import Conjecture.RayTest
import Conjecture.RayJoint
import Conjecture.LowTableBent
import Conjecture.SignedRadix
import Conjecture.WalshBudget
import Conjecture.ConeContent
import Conjecture.GridExposure
import Conjecture.ShiftMaskSum
import Conjecture.ShiftMaskMass
import Conjecture.ShiftMaskBudget
import Conjecture.BendWeight
import Conjecture.HighBends
import Conjecture.LucasWindow
import Conjecture.MovingFaces

#print axioms Conjecture.LucasWindow.bin_far
#print axioms Conjecture.LucasWindow.bin_zero
#print axioms Conjecture.LucasWindow.bin_derivative
#print axioms Conjecture.LucasWindow.bin_period
#print axioms Conjecture.LucasWindow.lucas
#print axioms Conjecture.LucasWindow.tag_lt
#print axioms Conjecture.LucasWindow.tag_eq_window
#print axioms Conjecture.LucasWindow.signature_lt
#print axioms Conjecture.LucasWindow.signature_fields
#print axioms Conjecture.LucasWindow.signature_eq_word
#print axioms Conjecture.LucasWindow.distinct_windows_bound
#print axioms Conjecture.ShiftMaskMass.pair_sum
#print axioms Conjecture.ShiftMaskMass.common_factor
#print axioms Conjecture.ShiftMaskMass.translated
#print axioms Conjecture.ShiftMaskMass.low_bit
#print axioms Conjecture.ShiftMaskMass.halve
#print axioms Conjecture.ShiftMaskMass.add_le
#print axioms Conjecture.ShiftMaskMass.mask
#print axioms Conjecture.ShiftMaskSum.total_plus
#print axioms Conjecture.ShiftMaskSum.slice_split
#print axioms Conjecture.ShiftMaskSum.term_low
#print axioms Conjecture.ShiftMaskSum.term_borrow
#print axioms Conjecture.ShiftMaskSum.term_high
#print axioms Conjecture.ShiftMaskSum.term_both
#print axioms Conjecture.ShiftMaskSum.even_layer
#print axioms Conjecture.ShiftMaskSum.odd_layer
#print axioms Conjecture.ShiftMaskSum.even_prior
#print axioms Conjecture.ShiftMaskSum.odd_prior
#print axioms Conjecture.ShiftMaskSum.list_step
#print axioms Conjecture.ShiftMaskBudget.potential
#print axioms Conjecture.ShiftMaskBudget.coeff_weighted
#print axioms Conjecture.ShiftMaskBudget.numerator_le
#print axioms Conjecture.ShiftMaskBudget.numerator_components_le
#print axioms Conjecture.ShiftMaskBudget.twelve_pow
#print axioms Conjecture.ShiftMaskBudget.coeff_bound
#print axioms Conjecture.ShiftMaskBudget.coeff_previous_bound
#print axioms Conjecture.MovingFaces.counts
#print axioms Conjecture.MovingFaces.all_masks
#print axioms Conjecture.MovingFaces.subsample
#print axioms Conjecture.MovingFaces.restricted
#print axioms Conjecture.BendWeight.potential_decay
#print axioms Conjecture.BendWeight.count_decay
#print axioms Conjecture.BendWeight.formula
#print axioms Conjecture.SignedRadix.scale_pos
#print axioms Conjecture.SignedRadix.value_bounds
#print axioms Conjecture.SignedRadix.leading_positive
#print axioms Conjecture.SignedRadix.leading_negative
#print axioms Conjecture.SignedRadix.nonzero_leading_sign
#print axioms Conjecture.SignedRadix.wrap_leading
#print axioms Conjecture.SignedRadix.wrap_in_interval
#print axioms Conjecture.SignedRadix.interval_mod_unique
#print axioms Conjecture.SignedRadix.drop_apply
#print axioms Conjecture.SignedRadix.zero_prefix
#print axioms Conjecture.SignedRadix.first_active_sign
#print axioms Conjecture.SignedRadix.wrapped_tail_negative
#print axioms Conjecture.SignedRadix.unwrapped_tail_positive
#print axioms Conjecture.SignedRadix.scale_add
#print axioms Conjecture.SignedRadix.value_split
#print axioms Conjecture.SignedRadix.truncation_bounds
#print axioms Conjecture.SignedRadix.early_active_of_large
#print axioms Conjecture.LowTableBent.sum_zero
#print axioms Conjecture.LowTableBent.sum_neg
#print axioms Conjecture.LowTableBent.sum_mul_left
#print axioms Conjecture.LowTableBent.character_signed
#print axioms Conjecture.LowTableBent.orthogonality
#print axioms Conjecture.LowTableBent.sum_point
#print axioms Conjecture.LowTableBent.walsh_exact
#print axioms Conjecture.LowTableBent.walsh_signed
#print axioms Conjecture.LowTableBent.walsh_square
#print axioms Conjecture.GridTest.grid
#print axioms Conjecture.DivisorGrid.down
#print axioms Conjecture.DivisorGrid.rounded
#print axioms Conjecture.DivisorGrid.flat_rectangle
#print axioms Conjecture.DivisorGrid.state_certificate
#print axioms Conjecture.DivisorGrid.stretch_divisor
#print axioms Conjecture.DivisorGrid.odd_stretch_prime
#print axioms Conjecture.DivisorGrid.ceiling_certificate
#print axioms Conjecture.DivisorGrid.max_height_step
#print axioms Conjecture.GridExposure.cone_dvd
#print axioms Conjecture.GridExposure.rectangle_iff_base
#print axioms Conjecture.GridExposure.square_iff_base
#print axioms Conjecture.GridExposure.leftNeighbors_length
#print axioms Conjecture.GridExposure.difference_eq_leftFold
#print axioms Conjecture.GridExposure.multiples_antiAdjacent
#print axioms Conjecture.GridExposure.fold_multiples_not_adjacent
#print axioms Conjecture.GridExposure.tests_split
#print axioms Conjecture.GridExposure.stretch_core
#print axioms Conjecture.GridExposure.path_stretch_core
#print axioms Conjecture.GridExposure.square_core
#print axioms Conjecture.GridExposure.left_endpoint_adjacent
#print axioms Conjecture.GridExposure.right_endpoint_adjacent
#print axioms Conjecture.GridExposure.multiples_filter_count
#print axioms Conjecture.GridExposure.two_sided_tests
#print axioms Conjecture.GridExposure.left_step_window
#print axioms Conjecture.GridExposure.right_step_window
#print axioms Conjecture.ConeContent.spread
#print axioms Conjecture.ConeContent.transversal
#print axioms Conjecture.ConeContent.chosen
#print axioms Conjecture.ConeContent.path
#print axioms Conjecture.EastService.excess_step
#print axioms Conjecture.EastService.excess_exact
#print axioms Conjecture.EastService.binary_iff_service
#print axioms Conjecture.EastService.energy_exact
#print axioms Conjecture.EastService.append_step
#print axioms Conjecture.EastService.append_excess_step
#print axioms Conjecture.EastService.append_suffix
#print axioms Conjecture.EastService.append_binary_iff
#print axioms Conjecture.EastDepth.lastBad_le
#print axioms Conjecture.EastDepth.lastBad_iff
#print axioms Conjecture.EastDepth.depth_le
#print axioms Conjecture.EastDepth.depth_iff
#print axioms Conjecture.EastDepth.last_nonbinary
#print axioms Conjecture.EastDepth.append_depth_certificate
#print axioms Conjecture.EastEnergy.local_account
#print axioms Conjecture.EastEnergy.local_exact
#print axioms Conjecture.EastEnergy.service_le_cancellation
#print axioms Conjecture.EastEnergy.append_exact_prefix
#print axioms Conjecture.EastEnergy.apex_exact
#print axioms Conjecture.EastEnergy.total_prefix_exact
#print axioms Conjecture.EastEnergy.total_energy_exact
#print axioms Conjecture.EastEnergy.nonbinary_count_le_energy
#print axioms Conjecture.EastEnergy.append_account_prefix
#print axioms Conjecture.EastEnergy.apex_account
#print axioms Conjecture.EastEnergy.prime_halfroot_account
#print axioms Conjecture.HighBends.expansion
#print axioms Conjecture.HighBends.budget
#print axioms Conjecture.HighBends.weighted
#print axioms Conjecture.RayTest.pair
#print axioms Conjecture.RayTest.twoRays
#print axioms Conjecture.RayJoint.zero_transfer
#print axioms Conjecture.RayJoint.zero_equivalence
#print axioms Conjecture.RayJoint.prime_zero_equivalence
#print axioms Conjecture.RayJoint.prefix_equivalence
#print axioms Conjecture.SiblingCensus.peel
#print axioms Conjecture.SiblingCensus.cost
#print axioms Conjecture.SiblingCensus.charge
#print axioms Conjecture.SiblingCensus.light
#print axioms Conjecture.SparseForecast.endpoint_union
#print axioms Conjecture.SparseForecast.hits_le
#print axioms Conjecture.SparseForecast.family_bound
#print axioms Conjecture.SparseForecast.covered
#print axioms Conjecture.StripPotential.cell_step
#print axioms Conjecture.StripPotential.peak_step
#print axioms Conjecture.StripPotential.peak_bound
#print axioms Conjecture.StripPotential.stock_growth
#print axioms Conjecture.StripPotential.strip_growth
#print axioms Conjecture.StripPotential.propagate
#print axioms Conjecture.StripPotential.clean_reaches
#print axioms Conjecture.StripPotential.activation_clean
#print axioms Conjecture.StripPotential.drive
#print axioms Conjecture.StripPotential.root_le
#print axioms Conjecture.StripPotential.drive_nonunit
#print axioms Conjecture.StripCensus.tally_join
#print axioms Conjecture.StripCensus.tally_le
#print axioms Conjecture.StripCensus.clean
#print axioms Conjecture.StripCensus.census
#print axioms Conjecture.WalshBudget.sum_add
#print axioms Conjecture.WalshBudget.sum_sub
#print axioms Conjecture.WalshBudget.sum_bound
#print axioms Conjecture.WalshBudget.supported
#print axioms Conjecture.WalshBudget.large_mem
#print axioms Conjecture.WalshBudget.packing
#print axioms Conjecture.BirthPeriod.integrate
#print axioms Conjecture.BirthPeriod.annihilator
#print axioms Conjecture.BirthPeriod.ternary
#print axioms Conjecture.BirthSpacing.separated
#print axioms Conjecture.BirthSpacing.coset
