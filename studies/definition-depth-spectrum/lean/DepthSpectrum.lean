import DepthSpectrum.Concavity
import DepthSpectrum.Realization
import DepthSpectrum.Obstruction

/-!
# Depth spectra of bare integral structures

* `Concavity`: the depth steps of the local index never increase, in every model.
* `Realization`: every normalized concave profile is the depth profile of an explicit model.
* `Obstruction`: a uniformly bounded index can lack a rational supremum. A vanishing step is
  sufficient for a rational supremum and is not necessary.

The commands below print the axioms of every public theorem and of the two model constructions.
The integer form of Fourier's argument uses none.
-/

/-! ## Concavity -/

#print axioms DepthSpectrum.depthStep_eq
#print axioms DepthSpectrum.kernelLattice_antitone
#print axioms DepthSpectrum.kernelDigit_antitone
#print axioms DepthSpectrum.depthStep_antitone_le
#print axioms DepthSpectrum.depthStep_antitone
#print axioms DepthSpectrum.depthStep_bounds
#print axioms DepthSpectrum.depthStep_eq_iff
#print axioms DepthSpectrum.depthStep_zero_implies_saturated
#print axioms DepthSpectrum.totalDepthStep_nil
#print axioms DepthSpectrum.totalDepthStep_cons
#print axioms DepthSpectrum.totalDepthStep_antitone_le
#print axioms DepthSpectrum.totalDepthStep_antitone

/-! ## Realization -/

#print axioms DepthSpectrum.ConcaveProfile.tail_nonneg
#print axioms DepthSpectrum.ConcaveProfile.mass_nonneg
#print axioms DepthSpectrum.ConcaveProfile.tail_antitone
#print axioms DepthSpectrum.ConcaveProfile.exists_cutoff
#print axioms DepthSpectrum.ConcaveProfile.mean_cutoff
#print axioms DepthSpectrum.ConcaveProfile.mean_cutoff_le
#print axioms DepthSpectrum.ConcaveProfile.mean_add
#print axioms DepthSpectrum.ConcaveProfile.mean_shift
#print axioms DepthSpectrum.ConcaveProfile.headSum_le
#print axioms DepthSpectrum.ConcaveProfile.mass_mul_le_headSum_sub
#print axioms DepthSpectrum.shift_zero
#print axioms DepthSpectrum.shift_add
#print axioms DepthSpectrum.shift_nonneg
#print axioms DepthSpectrum.le_shift
#print axioms DepthSpectrum.ConcaveProfile.logVol_eq
#print axioms DepthSpectrum.ConcaveProfile.Agree.symm
#print axioms DepthSpectrum.ConcaveProfile.Agree.maps
#print axioms DepthSpectrum.ConcaveProfile.lim_mul_le
#print axioms DepthSpectrum.ConcaveProfile.maps_zero_le
#print axioms DepthSpectrum.ConcaveProfile.logVol_mono
#print axioms DepthSpectrum.ConcaveProfile.logVol_congr
#print axioms DepthSpectrum.ConcaveProfile.int_le_of_mul_sub_nonpos
#print axioms DepthSpectrum.ConcaveProfile.agree_of_logVol_le
#print axioms DepthSpectrum.ConcaveProfile.logVol_modular
#print axioms DepthSpectrum.ConcaveProfile.logVol_twist
#print axioms DepthSpectrum.ConcaveProfile.logVol_const
#print axioms DepthSpectrum.ConcaveProfile.toLattice_eq
#print axioms DepthSpectrum.ConcaveProfile.maps_congr
#print axioms DepthSpectrum.ConcaveProfile.mapSup_congr
#print axioms DepthSpectrum.ConcaveProfile.infComap_congr
#print axioms DepthSpectrum.ConcaveProfile.twist_congr
#print axioms DepthSpectrum.lineRankModule_val_false
#print axioms DepthSpectrum.lineRankModule_val_true
#print axioms DepthSpectrum.map_tGen_line
#print axioms DepthSpectrum.ConcaveProfile.placeModule
#print axioms DepthSpectrum.ConcaveProfile.integralStructure
#print axioms DepthSpectrum.ConcaveProfile.tGen_integral
#print axioms DepthSpectrum.ConcaveProfile.mean_min
#print axioms DepthSpectrum.ConcaveProfile.realize_truncatedIndex_eq
#print axioms DepthSpectrum.ConcaveProfile.realize_depthStep_eq
#print axioms DepthSpectrum.ConcaveProfile.places_allIntegral
#print axioms DepthSpectrum.ConcaveProfile.realize_totalTruncatedIndex_eq
#print axioms DepthSpectrum.realize_concave_profile
#print axioms DepthSpectrum.depth_spectrum_classification
#print axioms DepthSpectrum.realize_with_height_bound

/-! ## Obstruction -/

#print axioms DepthSpectrum.fact_pos
#print axioms DepthSpectrum.dvd_fact
#print axioms DepthSpectrum.factSum_tail_strong
#print axioms DepthSpectrum.factSum_tail_bound
#print axioms DepthSpectrum.factSum_mono
#print axioms DepthSpectrum.factSum_upper
#print axioms DepthSpectrum.fourier_no_rat_lub_int
#print axioms DepthSpectrum.not_hasRatLub_of_gap
#print axioms DepthSpectrum.partialSum_invFact
#print axioms DepthSpectrum.partialSum_invFact_le_two
#print axioms DepthSpectrum.partialSum_invFact_gap
#print axioms DepthSpectrum.irrational_supremum_gap
#print axioms DepthSpectrum.irrational_supremum_obstruction
#print axioms DepthSpectrum.height_bound_does_not_imply_rat_lub
#print axioms DepthSpectrum.isRatLub_of_depthStep_zero
#print axioms DepthSpectrum.finite_support_has_rat_lub
#print axioms DepthSpectrum.depthStep_pos_of_not_hasRatLub
#print axioms DepthSpectrum.partialSum_telescoping
#print axioms DepthSpectrum.telescoping_infinite_support_has_rat_lub
