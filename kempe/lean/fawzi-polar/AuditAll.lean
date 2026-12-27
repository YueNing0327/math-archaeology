import Fawzi.ADimension
import Fawzi.ALeading
import Fawzi.BFacetDegree
import Fawzi.BPencilBirational
import Fawzi.BPencilClosed
import Fawzi.BProjectiveChart
import Fawzi.BSpaceDimension
import Fawzi.Minimum
import Fawzi.RouteA
import Fawzi.RouteB

/-! Public audit. Regenerate with python -B verify.py --prepare. -/

#print Fawzi.affineMatrix
#print Fawzi.spectrahedron
#print Fawzi.polar
#print Fawzi.BoundaryEquation
#print Fawzi.boundaryDegrees
#print Fawzi.HasEquation
#print Fawzi.DegreeBound
#print Fawzi.Body
#print Fawzi.Realization
#print Fawzi.Verified
#print Fawzi.A.target
#print Fawzi.B.target
#print Fawzi.A.gridU
#print Fawzi.A.gridLMI
#print Fawzi.A.pencilOrigH
#print Fawzi.A.pencilIntH
#print Fawzi.A.setOrig
#print Fawzi.A.setInt
#print Fawzi.A.uniformTarget
#print Fawzi.B.lineMatrix
#print Fawzi.B.constantMatrix
#print Fawzi.B.directionMatrix
#print Fawzi.B.degreeProduct
#print Fawzi.B.IsBoundaryBranch
#print Fawzi.B.realPolarFrontier
#print Fawzi.B.complexPolarClosure
#print Fawzi.B.HasPencilInverse
#print Fawzi.B.HasGenericNormalRank
#print Fawzi.B.pencilSet
#print Fawzi.B.projection
#print Fawzi.B.coneHilbert
#check Fawzi.A.bodyOrig
#check Fawzi.A.bodyInt
#check Fawzi.A.contactChart_int
#check Fawzi.A.dot_eOrig
#check Fawzi.A.dot_fOrig
#check Fawzi.A.mem_orig_lmi
#check Fawzi.A.orig_top
#check Fawzi.A.orig_top_unique
#check Fawzi.A.origY_continuous
#check Fawzi.A.orig_lambda_continuous
#check Fawzi.A.orig_chart_limit
#check Fawzi.A.orig_gridCost_limit
#check Fawzi.A.orig_lift
#check Fawzi.A.orig_normalize
#check Fawzi.A.orig_lift_cost
#check Fawzi.A.contactChart_orig
#check Fawzi.A.circle_eval_arc
#check Fawzi.A.circle_eval_gap
#check Fawzi.A.circle_eval_reference
#check Fawzi.A.circleDen_eventually_pos
#check Fawzi.A.circle_not_isUnit
#check Fawzi.A.remove_circle_factors
#check Fawzi.A.eval_circleLift
#check Fawzi.A.circle_remainder
#check Fawzi.A.circle_dvd_of_reference_zero
#check Fawzi.A.circle_reference_nonzero
#check Fawzi.A.circle_expansion
#check Fawzi.A.circle_cleared_reference
#check Fawzi.A.circle_residual_degree
#check Fawzi.A.degree_via_circle
#check Fawzi.A.section_degree
#check Fawzi.A.section_eval
#check Fawzi.A.ambient_circle_order
#check Fawzi.A.bottom_zero
#check Fawzi.A.no_ray_single_block
#check Fawzi.A.no_ray_cost_blocks
#check Fawzi.A.gridX_zero_forces_x
#check Fawzi.A.gridH_injective
#check Fawzi.A.gridH_zero_forces_coordinates
#check Fawzi.A.pencilOrigH_no_ray
#check Fawzi.A.pencilIntH_no_ray
#check Fawzi.A.degree_of_contact
#check Fawzi.A.diagBlocks_psd_iff
#check Fawzi.A.diagBlocks_pd_iff
#check Fawzi.A.oneBlock_scalar
#check Fawzi.A.oneBlock_psd_iff
#check Fawzi.A.oneBlock_pd_iff
#check Fawzi.A.cost_pair_psd_iff
#check Fawzi.A.gridLMI_one_iff
#check Fawzi.A.card_HCoord
#check Fawzi.A.card_origCoord
#check Fawzi.A.card_intCoord
#check Fawzi.A.exists_expansion
#check Fawzi.A.gridEntry_next
#check Fawzi.A.gridEntry_last
#check Fawzi.A.gridLast_eq
#check Fawzi.A.gridLabel_inj_right
#check Fawzi.A.gridLabel_inj_left
#check Fawzi.A.gridB_apply
#check Fawzi.A.gridC_apply
#check Fawzi.A.gridAt_square_sum
#check Fawzi.A.gridU_square_sum
#check Fawzi.A.gridEntry_add
#check Fawzi.A.gridEntry_smul
#check Fawzi.A.gridU_add
#check Fawzi.A.gridU_smul
#check Fawzi.A.gridIndex_lt
#check Fawzi.A.gridIndex_mono_left
#check Fawzi.A.gridIndex_mono_right
#check Fawzi.A.gridAt_abs_le
#check Fawzi.A.gridLabel_later
#check Fawzi.A.gridBC_apply
#check Fawzi.A.gridBC_error
#check Fawzi.A.gridCorrection_zero
#check Fawzi.A.grid_cross_terms
#check Fawzi.A.grid_error
#check Fawzi.A.pencilInt_integral
#check Fawzi.A.directionsInt_integral
#check Fawzi.A.squareTail_of_grid_cells
#check Fawzi.A.gridChain_tendsto
#check Fawzi.A.gridTolerance_nonneg
#check Fawzi.A.gridTolerance_tendsto
#check Fawzi.A.grid_zero_data
#check Fawzi.A.grid_zero_cost
#check Fawzi.A.support_displacement_limit
#check Fawzi.A.cost_along_parameter
#check Fawzi.A.expansion_of_normalized_limit
#check Fawzi.A.support_squeeze_limit
#check Fawzi.A.contactChart_leading
#check Fawzi.A.original_support_expansion
#check Fawzi.A.integer_support_expansion
#check Fawzi.A.cone_cost_comparison
#check Fawzi.A.residual_minimum
#check Fawzi.A.grid_minimum
#check Fawzi.A.displacement_div_pow_tendsto_zero
#check Fawzi.A.poly_div_pow_limit
#check Fawzi.A.order_le_of_relation
#check Fawzi.affineMatrix_pad
#check Fawzi.spectrahedron_pad
#check Fawzi.Verified.pad
#check Fawzi.Verified.weaken
#check Fawzi.A.origScale_bounds
#check Fawzi.A.intScale_bounds
#check Fawzi.A.uniform_of_target
#check Fawzi.A.pad_original
#check Fawzi.A.pad_integer
#check Fawzi.A.pad_pencilInt_integral
#check Fawzi.A.pad_directionsInt_integral
#check Fawzi.A.card_gridIdx
#check Fawzi.A.card_origIdx
#check Fawzi.A.card_intIdx
#check Fawzi.A.gridH_isSymm
#check Fawzi.A.gridX_isSymm
#check Fawzi.A.pencilOrigH_isSymm
#check Fawzi.A.pencilIntH_isSymm
#check Fawzi.A.gridH_zero
#check Fawzi.A.gridH_add
#check Fawzi.A.gridH_smul
#check Fawzi.A.gridX_add
#check Fawzi.A.gridX_smul
#check Fawzi.A.gridX_zero
#check Fawzi.A.gridH_exists
#check Fawzi.A.gridLMI_add
#check Fawzi.A.gridLMI_smul
#check Fawzi.A.pencilOrigH_add
#check Fawzi.A.pencilOrigH_smul
#check Fawzi.A.pencilIntH_add
#check Fawzi.A.pencilIntH_smul
#check Fawzi.A.pencilOrigH_zero
#check Fawzi.A.pencilIntH_zero
#check Fawzi.A.pencilOrig_eq
#check Fawzi.A.pencilInt_eq
#check Fawzi.A.setOrig_eq
#check Fawzi.A.setInt_eq
#check Fawzi.A.realizationOrig
#check Fawzi.A.realizationInt
#check Fawzi.A.posDef_exchange
#check Fawzi.A.pencilInt_posDef
#check Fawzi.A.gridShift_pos
#check Fawzi.A.gridShift_cost
#check Fawzi.A.pencilOrig_posDef
#check Fawzi.A.mainBlock_iff_schur
#check Fawzi.A.schur_of_mainBlock
#check Fawzi.A.mainBlock_of_zero_schur
#check Fawzi.A.unit_of_zero_schur
#check Fawzi.A.intertwine_of_zero_schur
#check Fawzi.A.factor_of_zero_schur
#check Fawzi.A.commute_of_zero_schur
#check Fawzi.A.square_of_zero_schur
#check Fawzi.A.trace_diagBlocks
#check Fawzi.A.trace_gram
#check Fawzi.A.equal_trace_of_factor
#check Fawzi.A.cross_equation_of_square
#check Fawzi.A.equal_trace_of_zero_schur
#check Fawzi.A.block_squares_of_zero_schur
#check Fawzi.A.half_trace_of_zero_schur
#check Fawzi.A.cost_of_zero_schur
#check Fawzi.A.intertwine_of_small_quadratic
#check Fawzi.A.symmetric_of_small_zero_schur
#check Fawzi.A.block_diagonal_of_small_zero_schur
#check Fawzi.A.eventually_one_add_posDef
#check Fawzi.A.eventually_zero_schur_structure
#check Fawzi.A.norm_le_trace_psd
#check Fawzi.A.schur_strictFDerivAt
#check Fawzi.A.trace_square_strictFDerivAt
#check Fawzi.A.schur_minimum
#check Fawzi.A.displacement_bound
#check Fawzi.A.supportGap_bound
#check Fawzi.A.maximizing_tendsto
#check Fawzi.A.projected_gap
#check Fawzi.A.chart_gap
#check Fawzi.A.contactChart_max
#check Fawzi.A.direction_dot
#check Fawzi.A.contactChart_support
#check Fawzi.A.contactChart_arc
#check Fawzi.A.abs_le_tailMaximum
#check Fawzi.A.square_step
#check Fawzi.A.SquareTail.dominates
#check Fawzi.A.SquareTail.tailMaximum_eq
#check Fawzi.A.SquareTail.step
#check Fawzi.A.SquareTail.bound
#check Fawzi.A.SquareTail.nonzero
#check Fawzi.A.SquareTail.terminal
#check Fawzi.A.SquareTail.ideal_bound
#check Fawzi.A.SquareTail.leading_error
#check Fawzi.A.SquareTail.cost
#check Fawzi.A.SquareTail.cost_error
#check Fawzi.A.SquareTail.local_sizes
#check Fawzi.A.SquareTail.eventually_cost
#check Fawzi.A.SquareTail.eventually_cost_of_tendsto
#check Fawzi.A.SquareTail.cost_expansion
#check Fawzi.A.initial_form_zero
#check Fawzi.A.transverse_order
#check Fawzi.A.exclude_distant_competitors
#check Fawzi.A.gridCost_tendsto_zero
#check Fawzi.A.original_value_expansion
#check Fawzi.A.integer_value_expansion
#check Fawzi.B.pencil_birational_and_normal_rank
#check Fawzi.B.pencil_birational
#check Fawzi.B.pencil_realization
#check Fawzi.B.pencil_body
#check Fawzi.B.explicit_pencil_body
#check Fawzi.B.relation_of_real_patch
#check Fawzi.B.signedHomogenize_relation
#check Fawzi.B.signedHomogenize_vanishes
#check Fawzi.B.pencil_degreeBound_of_generator
#check Fawzi.B.signedChart_signedHomogenize
#check Fawzi.B.complex_polynomial_split
#check Fawzi.B.polarIdeal_ne_bot
#check Fawzi.B.polarIdeal_le_chart
#check Fawzi.B.chart_minimalPrime
#check Fawzi.B.zariskiIrreducible_iff
#check Fawzi.B.zeroLocus_maximal_of_minimalPrime
#check Fawzi.B.branch_of_signedHomogenize
#check Fawzi.B.signedHomogenize_not_dvd_X
#check Fawzi.B.boundary_branch
#check Fawzi.B.signedChart_real
#check Fawzi.B.homogeneous_eval_chart
#check Fawzi.B.homogeneous_eval_patch
#check Fawzi.B.patch_vanishingIdeal
#check Fawzi.B.pencil_real_patch_dense
#check Fawzi.B.coefficientMatrix_map_complex
#check Fawzi.B.projection_map_complex
#check Fawzi.B.rank_factorization
#check Fawzi.B.rank_map_complex
#check Fawzi.B.cellMonomial_add
#check Fawzi.B.cellMonomial_single
#check Fawzi.B.cellMonomial_mem
#check Fawzi.B.sum_isSymm
#check Fawzi.B.cong_isSymm
#check Fawzi.B.systemMatrix_mulVec
#check Fawzi.B.sys_eq_iff
#check Fawzi.B.continuous_systemMatrix
#check Fawzi.B.continuous_read_cong
#check Fawzi.B.systemSolution_iff
#check Fawzi.B.continuousAt_systemSolution
#check Fawzi.B.det_sys_ne_zero
#check Fawzi.B.Standard.chain_le
#check Fawzi.B.Standard.rank_coloring
#check Fawzi.B.Standard.coloring
#check Fawzi.B.complex_annihilator_scalar
#check Fawzi.B.pencil_patch_complex
#check Fawzi.B.centerIndex_injective
#check Fawzi.B.mem_center_iff
#check Fawzi.B.weighted_solve
#check Fawzi.B.line_sum_exterior
#check Fawzi.B.extend_line
#check Fawzi.B.centerBlock_surjective
#check Fawzi.B.centerBlock_injective_zero
#check Fawzi.B.trace_centralMatrix_mul
#check Fawzi.B.centralCompression_bijective
#check Fawzi.B.centralCompression_traceZero_bijective
#check Fawzi.B.rank_compression
#check Fawzi.B.compressionDet_homogeneous
#check Fawzi.B.compressionDet_eval
#check Fawzi.B.compressionDet_vanishes
#check Fawzi.B.coneFunctionField_trdeg
#check Fawzi.B.coneFunctionField_dimension
#check Fawzi.B.eval_gramPullback
#check Fawzi.B.gram_mem_symmetricRankCone
#check Fawzi.B.vanishingIdeal_symmetricRankCone_eq_ker
#check Fawzi.B.vanishingIdeal_symmetricRankCone_isPrime
#check Fawzi.B.traceForm_homogeneous
#check Fawzi.B.traceForm_eval
#check Fawzi.B.coneQuotient_eq_zero
#check Fawzi.B.rankCone_of_homogeneous_relations
#check Fawzi.B.cone_center_zero
#check Fawzi.B.rankCone_projection_finite
#check Fawzi.B.fractionRing_of_denominators
#check Fawzi.B.coneRing_schur_denominators
#check Fawzi.B.coneFunctionField_rational
#check Fawzi.B.schurCoordinates_aeval
#check Fawzi.B.schurCoordinates_independent
#check Fawzi.B.schurCoordinates_identity
#check Fawzi.B.coneRing_domain
#check Fawzi.B.coneRing_algebraic_schurCoordinates
#check Fawzi.B.schurCoordinates_transcendenceBasis
#check Fawzi.B.coneRing_trdeg
#check Fawzi.B.det_homogeneous
#check Fawzi.B.cramer_homogeneous
#check Fawzi.B.eval_cramer_of_solution
#check Fawzi.B.homogeneous_cramer
#check Fawzi.B.eval_signedChart
#check Fawzi.B.signedChart_injective_homogeneous
#check Fawzi.B.signedChart_totalDegree_le
#check Fawzi.B.exists_signedChart_lift
#check Fawzi.B.signedChart_totalDegree
#check Fawzi.B.signedChart_irreducible
#check Fawzi.B.eq_zero_of_real_open
#check Fawzi.B.cone_density
#check Fawzi.B.chooseTuple_insert
#check Fawzi.B.chooseTuple_succ
#check Fawzi.B.chooseTuple_prefix
#check Fawzi.B.chooseTuple_degree
#check Fawzi.B.chooseDetSum_plain
#check Fawzi.B.chooseDetSum_self
#check Fawzi.B.chooseDetSum_expand
#check Fawzi.B.chooseDetSum_degree
#check Fawzi.B.upperLine_card_zero
#check Fawzi.B.pencilIndex_card_exterior
#check Fawzi.B.upperPositions_card
#check Fawzi.B.upperPositions_center_card
#check Fawzi.B.pencilIndex_card
#check Fawzi.B.outsideLine_subset
#check Fawzi.B.outsideLine_card
#check Fawzi.B.standardHilbert_natDegree_of_rank
#check Fawzi.B.standardHilbert_coeff_of_rank
#check Fawzi.B.Standard.card_le_pencil
#check Fawzi.B.homogeneous_mem_irrelevant_pow
#check Fawzi.B.center_reduction_threshold
#check Fawzi.B.component_mul_mem
#check Fawzi.B.homogeneous_center_reduction
#check Fawzi.B.projection_eventually_generated
#check Fawzi.B.projection_finite
#check Fawzi.B.pencil_center_misses_cone
#check Fawzi.B.pencil_projection_finite
#check Fawzi.B.outerIndex_injective
#check Fawzi.B.outerIndex_outside
#check Fawzi.B.exists_outerIndex
#check Fawzi.B.mul_outerFrame_apply
#check Fawzi.B.outerFrame_orthonormal
#check Fawzi.B.outerFrame_central_zero
#check Fawzi.B.outerFrame_zero_iff
#check Fawzi.B.outerFrame_gram
#check Fawzi.B.outerFrame_posDef
#check Fawzi.B.normalMinor_eval
#check Fawzi.B.normalMinor_homogeneous
#check Fawzi.B.rank_of_compression
#check Fawzi.B.cone_contains_full_rank
#check Fawzi.B.full_rank_in_pencil_open
#check Fawzi.B.pencil_normal_rank_le
#check Fawzi.B.pencil_normal_rank_generic
#check Fawzi.B.diagonal_gram
#check Fawzi.B.symmetric_gram
#check Fawzi.B.coneGram_cellMonomial
#check Fawzi.B.coeff_coneGram_cellMonomial
#check Fawzi.B.coeff_coneGram_ne_zero_iff
#check Fawzi.B.det_row_diff
#check Fawzi.B.sum_choose_interval
#check Fawzi.B.gtCount_det
#check Fawzi.B.gtCount_sum_det
#check Fawzi.B.gt_det_normalization
#check Fawzi.B.sourcePiece_eq_power
#check Fawzi.B.imagePiece_eq_map
#check Fawzi.B.imagePiece_mono
#check Fawzi.B.sourcePiece_finite
#check Fawzi.B.denominator_power
#check Fawzi.B.denominator_uniform
#check Fawzi.B.hilbert_shift
#check Fawzi.B.standardExponent_finite
#check Fawzi.B.mem_standardSupports
#check Fawzi.B.standardExponent_card
#check Fawzi.B.supportPolynomial_eval
#check Fawzi.B.supportPolynomial_natDegree
#check Fawzi.B.supportPolynomial_coeff
#check Fawzi.B.standardHilbert_eval
#check Fawzi.B.standardHilbert_natDegree
#check Fawzi.B.standardHilbert_coeff
#check Fawzi.B.homogeneous_finrank_choose
#check Fawzi.B.homogeneous_kernel_image
#check Fawzi.B.imagePiece_finrank
#check Fawzi.B.normalized_polynomial_limit
#check Fawzi.B.shifted_choose_limit
#check Fawzi.B.cast_hypersurfaceHilbert
#check Fawzi.B.hypersurfaceHilbert_limit
#check Fawzi.B.hilbert_lead
#check Fawzi.B.coneHilbert_eq_card
#check Fawzi.B.standardHilbert_eval_cone
#check Fawzi.B.Holes.prefixCount_le
#check Fawzi.B.Holes.prefixCount_order
#check Fawzi.B.Holes.order_lt_iff
#check Fawzi.B.Holes.prefixCount_compl
#check Fawzi.B.Holes.step_iff_prefix
#check Fawzi.B.Holes.interlaces_iff_prefix
#check Fawzi.B.Holes.step_iff_interlaces
#check Fawzi.B.Holes.range_order
#check Fawzi.B.Holes.full_step
#check Fawzi.B.Holes.finite_paths
#check Fawzi.B.Holes.subset_head
#check Fawzi.B.Holes.card_head
#check Fawzi.B.Holes.card_gaps
#check Fawzi.B.Holes.mono_head
#check Fawzi.B.Holes.head_lt
#check Fawzi.B.Holes.image_head
#check Fawzi.B.Holes.recover_row
#check Fawzi.B.Holes.step_head
#check Fawzi.B.Holes.step_iff_heads
#check Fawzi.B.Holes.tail_interlaces
#check Fawzi.B.Holes.holes_subset
#check Fawzi.B.Holes.occupied_card
#check Fawzi.B.Holes.step_of_interlaces
#check Fawzi.B.Holes.head_prepend
#check Fawzi.B.Holes.mem_children
#check Fawzi.B.Holes.mono_child
#check Fawzi.B.Holes.bounded_child
#check Fawzi.B.Holes.paths_zero_subsingleton
#check Fawzi.B.Holes.slice_zero_nonempty
#check Fawzi.B.Holes.slice_card
#check Fawzi.B.Holes.gapSet_eq_iff
#check Fawzi.B.pathRows_card
#check Fawzi.B.signedHomogenize_homogeneous
#check Fawzi.B.signedHomogenize_eval
#check Fawzi.B.signedHomogenize_real_eval
#check Fawzi.B.signedHomogenize_ne_zero
#check Fawzi.B.signedHomogenize_totalDegree
#check Fawzi.B.columnMultiplicity_apply
#check Fawzi.B.mem_columnMultiplicity
#check Fawzi.B.sum_columnMultiplicity
#check Fawzi.B.sum_columnCost
#check Fawzi.B.gramExponent_endpoint
#check Fawzi.B.Standard.nested_columns
#check Fawzi.B.Standard.separating_term
#check Fawzi.B.standard_linearIndependent
#check Fawzi.B.standard_degree_linearIndependent
#check Fawzi.B.upper_support_large
#check Fawzi.B.hitRows_large
#check Fawzi.B.hitRows_le_rank
#check Fawzi.B.rank_gt_of_momentZero
#check Fawzi.B.pathRows_card_chooseDetSum
#check Fawzi.B.maximal_card_chooseDetSum
#check Fawzi.B.maximal_card_chooseDetSum_of_le
#check Fawzi.B.mem_upperLine_iff
#check Fawzi.B.weight_ne_zero
#check Fawzi.B.weighted_unique
#check Fawzi.B.quadratic_chain_rule
#check Fawzi.B.quadratic_tangent
#check Fawzi.B.normal_homogeneous
#check Fawzi.B.normal_eval
#check Fawzi.B.normal_isSymm
#check Fawzi.B.annihilate_of_trace_variations
#check Fawzi.B.congruence_expand
#check Fawzi.B.normal_mul_congruence
#check Fawzi.B.normal_mul_factor
#check Fawzi.B.normal_mul
#check Fawzi.B.full_gram_eventually
#check Fawzi.B.gram_cast
#check Fawzi.B.exists_real_normal_rank
#check Fawzi.B.exists_normal_rank
#check Fawzi.isOpen_posDef_of_isSymm
#check Fawzi.continuous_affineMatrix
#check Fawzi.isSymm_affineMatrix
#check Fawzi.zero_mem_interior_spectrahedron
#check Fawzi.isClosed_spectrahedron
#check Fawzi.isCompact_spectrahedron_of_no_ray
#check Fawzi.eq_zero_of_posSemidef_trace_zero
#check Fawzi.body_of_trace_zero
#check Fawzi.B.rank_sum_le
#check Fawzi.B.rank_ge_of_augmented
#check Fawzi.B.psd_of_augmented
#check Fawzi.B.continuous_moveFrame
#check Fawzi.B.moveFrame_base
#check Fawzi.B.moveFrame_mul
#check Fawzi.B.annihilator_iff
#check Fawzi.B.homogeneous_unique
#check Fawzi.B.unique_annihilator
#check Fawzi.B.open_augmented
#check Fawzi.B.gram_trace_eventually
#check Fawzi.B.real_open_patch
#check Fawzi.B.EdgePair.mass_comm
#check Fawzi.B.EdgePair.mass_add
#check Fawzi.B.EdgePair.mass_sum
#check Fawzi.B.EdgePair.margin
#check Fawzi.B.EdgePair.tail_head
#check Fawzi.B.EdgePair.inclusion_exclusion
#check Fawzi.B.EdgePair.extremal
#check Fawzi.B.EdgePair.threshold_bound
#check Fawzi.B.EdgePair.val_decomp
#check Fawzi.B.EdgePair.cost_identity
#check Fawzi.B.EdgePair.atom_decomp
#check Fawzi.B.EdgePair.recover_margin
#check Fawzi.B.EdgePair.recover_atom
#check Fawzi.B.EdgePair.atom_count
#check Fawzi.B.EdgePair.recover
#check Fawzi.B.pairing_optimal
#check Fawzi.B.pencil_patch_full
#check Fawzi.B.pencil_patch
#check Fawzi.B.pencil_patch_unique
#check Fawzi.B.mem_layerRows
#check Fawzi.B.layerRows_subset_range
#check Fawzi.B.card_eq_sum_layerRows
#check Fawzi.B.Standard.layerRows_card_le
#check Fawzi.B.sum_min_layer
#check Fawzi.B.Standard.card_le
#check Fawzi.B.Standard.layerRows_card_eq
#check Fawzi.B.Standard.pathRows
#check Fawzi.B.mem_supportOfLayers
#check Fawzi.B.supportOfLayers_layerRows
#check Fawzi.B.layerRows_supportOfLayers
#check Fawzi.B.PathRows.compare
#check Fawzi.B.PathRows.standard
#check Fawzi.B.PathRows.card_eq
#check Fawzi.B.maximal_iff_pathRows
#check Fawzi.B.lineMatrix_isSymm
#check Fawzi.B.centralMatrix_isSymm
#check Fawzi.B.constantMatrix_isSymm
#check Fawzi.B.rawMatrix_isSymm
#check Fawzi.B.directionMatrix_isSymm
#check Fawzi.B.trace_firstLine
#check Fawzi.B.trace_directionMatrix
#check Fawzi.B.constantMatrix_integer
#check Fawzi.B.rawMatrix_integer
#check Fawzi.B.directionMatrix_integer
#check Fawzi.B.constantMatrix_eq_vandermonde
#check Fawzi.B.constantMatrix_posDef
#check Fawzi.B.lineSlot_sum
#check Fawzi.B.outside_coefficient_sum
#check Fawzi.B.line_coefficients_zero
#check Fawzi.B.trace_centralMatrix_ne_zero
#check Fawzi.B.exteriorZero_injective
#check Fawzi.B.directionMatrix_linearIndependent
#check Fawzi.B.pencil_inverse_denominator
#check Fawzi.B.pencil_inverse_fraction_ring
#check Fawzi.B.pencil_functionField_of_inverse
#check Fawzi.B.pencil_functionField
#check Fawzi.B.pencil_functionField_rational
#check Fawzi.B.pencil_branch_of_generator
#check Fawzi.B.pencilCoordinates_integral
#check Fawzi.B.pencil_point_lifts
#check Fawzi.B.pencil_image_iff
#check Fawzi.B.pencil_closed_image
#check Fawzi.B.relation_components_of_scaling
#check Fawzi.B.pencil_relation_component
#check Fawzi.B.pencil_has_homogeneous_relation
#check Fawzi.B.pencil_equation
#check Fawzi.B.projection_zero_of_mem_momentKernel
#check Fawzi.B.mem_momentKernel_iff
#check Fawzi.B.coefficientMatrix_isSymm
#check Fawzi.B.coefficientMatrix_linearIndependent
#check Fawzi.B.mem_pencilSpace_iff
#check Fawzi.B.trace_slice_iff
#check Fawzi.B.pencilCoordinates_eval
#check Fawzi.B.pencilForms_eval
#check Fawzi.B.pencilCoordinates_eq_zero
#check Fawzi.B.pencilCoordinates_eq_mul
#check Fawzi.B.pencil_hilbert_shift
#check Fawzi.B.dense_pencil_open
#check Fawzi.B.projective_unique_of_cramer
#check Fawzi.B.pencil_inverse_of_normal
#check Fawzi.B.independent_after_deleting
#check Fawzi.B.pencil_independent_after_deleting
#check Fawzi.B.pencil_principal_homogeneous_relation
#check Fawzi.B.pencilHilbert_of_principal
#check Fawzi.B.pencil_degree_of_shift
#check Fawzi.B.pencil_degree_preserved
#check Fawzi.B.pencil_degree_card_of_normal
#check Fawzi.B.pencil_degree_card
#check Fawzi.B.pencil_equation_with_degree_card
#check Fawzi.B.relation_dvd_aux
#check Fawzi.B.relation_dvd
#check Fawzi.B.principal_relation
#check Fawzi.B.radialPolynomial_homogeneous
#check Fawzi.B.radialPolynomial_coeff
#check Fawzi.B.homogeneous_of_dvd
#check Fawzi.B.nonzero_generic_partial
#check Fawzi.B.principal_homogeneous_relation
#check Fawzi.B.degreeProduct_pos
#check Fawzi.B.degreeProduct_square_lower
#check Fawzi.B.degreeProduct_bound_split
#check Fawzi.B.degreeProduct_bound
#check Fawzi.B.nat_bound_of_degreeProduct_le
#check Fawzi.B.degreeProduct_factorial
#check Fawzi.B.degreeProduct_binomial
#check Fawzi.B.trace_mul_eq_zero_of_directionSpace
#check Fawzi.B.trace_mul_eq_zero_of_removeTrace
#check Fawzi.B.momentZero_of_projection_zero
#check Fawzi.B.trace_central_zero_of_projection_zero
#check Fawzi.B.projection_apply
#check Fawzi.B.projection_none
#check Fawzi.B.projection_some
#check Fawzi.B.trace_lineMatrix_mul
#check Fawzi.B.pencil_chart_cover
#check Fawzi.B.pencil_chart_normalize
#check Fawzi.B.pencil_chart_ratio
#check Fawzi.B.chartCoordinates_self
#check Fawzi.B.chartCoordinates_adjoin
#check Fawzi.B.pencil_projective_chart_finite
#check Fawzi.B.chooseDetSum_product
#check Fawzi.B.maximal_count_product
#check Fawzi.B.pencil_degree_product
#check Fawzi.B.symmetric_cone_degree
#check Fawzi.B.trace_affine_polar
#check Fawzi.B.gram_frontier_of_contact
#check Fawzi.B.pencil_conjugate_relation
#check Fawzi.B.real_coefficients_of_normalized
#check Fawzi.B.pencil_real_equation
#check Fawzi.B.normal_kernel_trivial
#check Fawzi.B.unique_of_normal
#check Fawzi.B.Recovery.coefficients_homogeneous
#check Fawzi.B.Recovery.rightSide_homogeneous
#check Fawzi.B.Recovery.eval_coefficients
#check Fawzi.B.Recovery.full_column_rank
#check Fawzi.B.Recovery.is_solution
#check Fawzi.B.recover_of_normal
#check Fawzi.B.eval_degreeProduct_of_roots
#check Fawzi.B.schurBlock_isSymm
#check Fawzi.B.schurColumns_read
#check Fawzi.B.schurBlock_read
#check Fawzi.B.read_of_schurColumns
#check Fawzi.B.schur_completion
#check Fawzi.B.schur_adjugate_identity
#check Fawzi.B.schurDenominator_eval
#check Fawzi.B.schurDenominator_ne_zero
#check Fawzi.B.schurNumerator_eval
#check Fawzi.B.mem_trace_slice
#check Fawzi.B.trace_centralMatrix_pos
#check Fawzi.B.central_witness
#check Fawzi.B.upperPositionCoordinates_bijective
#check Fawzi.B.finrank_symmetricSpace
#check Fawzi.B.finrank_symmetricTraceZero
#check Fawzi.B.finrank_momentSpace
#check Fawzi.B.finrank_momentKernel
#check Fawzi.B.removeTrace_apply
#check Fawzi.B.removeTrace_raw_mem
#check Fawzi.B.removeTrace_line_mem
#check Fawzi.B.zeroth_line_mem
#check Fawzi.B.constantMatrix_eq_sum
#check Fawzi.B.removeTrace_constant_mem
#check Fawzi.B.trace_constantMatrix_ne_zero
#check Fawzi.B.cellMonomial_mem_span_standard
#check Fawzi.B.sourcePiece_eq_span_standard
#check Fawzi.B.sort_insert_upper
#check Fawzi.B.wedgeSum_powersetCard
#check Fawzi.B.chooseVector_anticomm
#check Fawzi.B.chooseVector_sq_zero
#check Fawzi.B.chooseVectorPoly_eval
#check Fawzi.B.chooseTop_apply
#check Fawzi.B.chooseTop_wedgeSum
#check Fawzi.B.wedgeSum_add
#check Fawzi.B.wedgeSum_one_anticommute
#check Fawzi.B.wedgeSum_two_commute
#check Fawzi.B.wedgeSum_mul_one
#check Fawzi.B.wedgeSum_odd
#check Fawzi.B.wedgeSum_mul_two
#check Fawzi.B.wedgeSum_even
#check Fawzi.B.wedgeSum_zero
#check Fawzi.B.wedgeSum_zero_succ
#check Fawzi.B.wedgeSum_succ_succ
#check Fawzi.B.wedgeSum_eq_zero_of_lt
#check Fawzi.B.poly_eq_of_nat_eval_eq
#check Fawzi.B.natEvalHom_apply
#check Fawzi.B.poly_nat_eval_mul
#check Fawzi.B.poly_nat_eval_pow
#check Fawzi.B.poly_nat_eval_comp
#check Fawzi.B.wedgePoly_zero
#check Fawzi.B.wedgePoly_eval
#check Fawzi.B.wedgePoly_succ
#check Fawzi.B.wedgePoly_odd
#check Fawzi.B.wedgePoly_even
#check Fawzi.B.wedgePoly_reverse
#check Fawzi.B.wedgePrefix_eval
#check Fawzi.B.wedgePrefix_degree
#check Fawzi.B.translateW_nat
#check Fawzi.B.translateW_zero
#check Fawzi.B.translateW_step
#check Fawzi.B.translateW_back
#check Fawzi.B.wedge_origin
#check Fawzi.B.wedge_even_order
#check Fawzi.B.wedge_zero_order
#check Fawzi.B.wedge_order
#check Fawzi.B.eval_scalar_mul
#check Fawzi.B.eval_scalar_pow
#check Fawzi.B.eval_scalar_comp
#check Fawzi.B.exists_eval_linear
#check Fawzi.B.transfer_root_power
#check Fawzi.trace_affine_mul
#check Fawzi.continuous_dualMap
#check Fawzi.convex_dualCut
#check Fawzi.convex_dualImage
#check Fawzi.bipolar_subset
#check Fawzi.hermitian_affine
#check Fawzi.polar_dualImage
#check Fawzi.polar_spectrahedron
#check Fawzi.dual_certificate
#check Fawzi.psd_factor
#check Fawzi.trace_psd_mul_factor_nonneg
#check Fawzi.trace_psd_mul_nonneg
#check Fawzi.complement_of_trace_zero
#check Fawzi.trace_pd_mul_pos
#check Fawzi.isCompact_dualCut
#check Fawzi.extend_derivation_etale
#check Fawzi.derivation_of_basis
#check Fawzi.derivation_of_independent
#check Fawzi.independent_in_field
#check Fawzi.exists_generic_derivations
#check Fawzi.derivation_matrix_product
#check Fawzi.derivation_tangent
#check Fawzi.impossible_generic_contact
#check Fawzi.dependent_of_contact
#check Fawzi.hasEquation_of_certificates
#check Fawzi.hasEquation_of_posDef
#check Fawzi.HasEquation.least
#check Fawzi.Verified.minimum
#check Fawzi.A.degreeOrig
#check Fawzi.A.degreeInt
#check Fawzi.A.verifiedOrig
#check Fawzi.A.verifiedInt
#check Fawzi.A.all_orders_original
#check Fawzi.A.all_orders_integer
#check Fawzi.B.exact_branch
#check Fawzi.B.degree_of_pencil
#check Fawzi.B.verified
#check Fawzi.support_attained
#check Fawzi.dotProduct_le_support
#check Fawzi.continuous_support
#check Fawzi.mem_polar_iff
#check Fawzi.frontier_polar_of_contact
#check Fawzi.mem_frontier_polar_iff
#check Fawzi.normalize_mem_frontier_polar

-- Fawzi.ABody
#print axioms Fawzi.A.bodyOrig
#print axioms Fawzi.A.bodyInt

-- Fawzi.AChartInt
#print axioms Fawzi.A.contactChart_int

-- Fawzi.AChartNorth
#print axioms Fawzi.A.dot_eOrig
#print axioms Fawzi.A.dot_fOrig
#print axioms Fawzi.A.mem_orig_lmi
#print axioms Fawzi.A.orig_top
#print axioms Fawzi.A.orig_top_unique
#print axioms Fawzi.A.origY_continuous
#print axioms Fawzi.A.orig_lambda_continuous
#print axioms Fawzi.A.orig_chart_limit
#print axioms Fawzi.A.orig_gridCost_limit

-- Fawzi.AChartOrig
#print axioms Fawzi.A.orig_lift
#print axioms Fawzi.A.orig_normalize
#print axioms Fawzi.A.orig_lift_cost
#print axioms Fawzi.A.contactChart_orig

-- Fawzi.ACircle
#print axioms Fawzi.A.circle_eval_arc
#print axioms Fawzi.A.circle_eval_gap
#print axioms Fawzi.A.circle_eval_reference
#print axioms Fawzi.A.circleDen_eventually_pos
#print axioms Fawzi.A.circle_not_isUnit
#print axioms Fawzi.A.remove_circle_factors
#print axioms Fawzi.A.eval_circleLift
#print axioms Fawzi.A.circle_remainder
#print axioms Fawzi.A.circle_dvd_of_reference_zero
#print axioms Fawzi.A.circle_reference_nonzero
#print axioms Fawzi.A.circle_expansion
#print axioms Fawzi.A.circle_cleared_reference
#print axioms Fawzi.A.circle_residual_degree
#print axioms Fawzi.A.degree_via_circle

-- Fawzi.ACircleRoute
#print axioms Fawzi.A.section_degree
#print axioms Fawzi.A.section_eval
#print axioms Fawzi.A.ambient_circle_order

-- Fawzi.ACompact
#print axioms Fawzi.A.bottom_zero
#print axioms Fawzi.A.no_ray_single_block
#print axioms Fawzi.A.no_ray_cost_blocks
#print axioms Fawzi.A.gridX_zero_forces_x
#print axioms Fawzi.A.gridH_injective
#print axioms Fawzi.A.gridH_zero_forces_coordinates
#print axioms Fawzi.A.pencilOrigH_no_ray
#print axioms Fawzi.A.pencilIntH_no_ray

-- Fawzi.AContact
#print axioms Fawzi.A.degree_of_contact

-- Fawzi.ACostBlocks
#print axioms Fawzi.A.diagBlocks_psd_iff
#print axioms Fawzi.A.diagBlocks_pd_iff
#print axioms Fawzi.A.oneBlock_scalar
#print axioms Fawzi.A.oneBlock_psd_iff
#print axioms Fawzi.A.oneBlock_pd_iff
#print axioms Fawzi.A.cost_pair_psd_iff
#print axioms Fawzi.A.gridLMI_one_iff

-- Fawzi.ADimension
#print axioms Fawzi.A.card_HCoord
#print axioms Fawzi.A.card_origCoord
#print axioms Fawzi.A.card_intCoord

-- Fawzi.AExpansion
#print axioms Fawzi.A.exists_expansion

-- Fawzi.AGrid
#print axioms Fawzi.A.gridEntry_next
#print axioms Fawzi.A.gridEntry_last
#print axioms Fawzi.A.gridLast_eq
#print axioms Fawzi.A.gridLabel_inj_right
#print axioms Fawzi.A.gridLabel_inj_left
#print axioms Fawzi.A.gridB_apply
#print axioms Fawzi.A.gridC_apply
#print axioms Fawzi.A.gridAt_square_sum
#print axioms Fawzi.A.gridU_square_sum
#print axioms Fawzi.A.gridEntry_add
#print axioms Fawzi.A.gridEntry_smul
#print axioms Fawzi.A.gridU_add
#print axioms Fawzi.A.gridU_smul

-- Fawzi.AGridError
#print axioms Fawzi.A.gridIndex_lt
#print axioms Fawzi.A.gridIndex_mono_left
#print axioms Fawzi.A.gridIndex_mono_right
#print axioms Fawzi.A.gridAt_abs_le
#print axioms Fawzi.A.gridLabel_later
#print axioms Fawzi.A.gridBC_apply
#print axioms Fawzi.A.gridBC_error
#print axioms Fawzi.A.gridCorrection_zero
#print axioms Fawzi.A.grid_cross_terms
#print axioms Fawzi.A.grid_error

-- Fawzi.AGridInteger
#print axioms Fawzi.A.pencilInt_integral
#print axioms Fawzi.A.directionsInt_integral

-- Fawzi.AGridTail
#print axioms Fawzi.A.squareTail_of_grid_cells
#print axioms Fawzi.A.gridChain_tendsto
#print axioms Fawzi.A.gridTolerance_nonneg
#print axioms Fawzi.A.gridTolerance_tendsto
#print axioms Fawzi.A.grid_zero_data
#print axioms Fawzi.A.grid_zero_cost

-- Fawzi.ALeading
#print axioms Fawzi.A.support_displacement_limit
#print axioms Fawzi.A.cost_along_parameter
#print axioms Fawzi.A.expansion_of_normalized_limit
#print axioms Fawzi.A.support_squeeze_limit
#print axioms Fawzi.A.contactChart_leading
#print axioms Fawzi.A.original_support_expansion
#print axioms Fawzi.A.integer_support_expansion

-- Fawzi.ALocal
#print axioms Fawzi.A.cone_cost_comparison
#print axioms Fawzi.A.residual_minimum

-- Fawzi.AMinimum
#print axioms Fawzi.A.grid_minimum

-- Fawzi.AOrder
#print axioms Fawzi.A.displacement_div_pow_tendsto_zero
#print axioms Fawzi.A.poly_div_pow_limit
#print axioms Fawzi.A.order_le_of_relation

-- Fawzi.APadding
#print axioms Fawzi.affineMatrix_pad
#print axioms Fawzi.spectrahedron_pad
#print axioms Fawzi.Verified.pad
#print axioms Fawzi.Verified.weaken
#print axioms Fawzi.A.origScale_bounds
#print axioms Fawzi.A.intScale_bounds
#print axioms Fawzi.A.uniform_of_target
#print axioms Fawzi.A.pad_original
#print axioms Fawzi.A.pad_integer
#print axioms Fawzi.A.pad_pencilInt_integral
#print axioms Fawzi.A.pad_directionsInt_integral

-- Fawzi.APencil
#print axioms Fawzi.A.card_gridIdx
#print axioms Fawzi.A.card_origIdx
#print axioms Fawzi.A.card_intIdx
#print axioms Fawzi.A.gridH_isSymm
#print axioms Fawzi.A.gridX_isSymm
#print axioms Fawzi.A.pencilOrigH_isSymm
#print axioms Fawzi.A.pencilIntH_isSymm
#print axioms Fawzi.A.gridH_zero
#print axioms Fawzi.A.gridH_add
#print axioms Fawzi.A.gridH_smul
#print axioms Fawzi.A.gridX_add
#print axioms Fawzi.A.gridX_smul
#print axioms Fawzi.A.gridX_zero
#print axioms Fawzi.A.gridH_exists
#print axioms Fawzi.A.gridLMI_add
#print axioms Fawzi.A.gridLMI_smul
#print axioms Fawzi.A.pencilOrigH_add
#print axioms Fawzi.A.pencilOrigH_smul
#print axioms Fawzi.A.pencilIntH_add
#print axioms Fawzi.A.pencilIntH_smul
#print axioms Fawzi.A.pencilOrigH_zero
#print axioms Fawzi.A.pencilIntH_zero
#print axioms Fawzi.A.pencilOrig_eq
#print axioms Fawzi.A.pencilInt_eq
#print axioms Fawzi.A.setOrig_eq
#print axioms Fawzi.A.setInt_eq
#print axioms Fawzi.A.realizationOrig
#print axioms Fawzi.A.realizationInt

-- Fawzi.APosDef
#print axioms Fawzi.A.posDef_exchange
#print axioms Fawzi.A.pencilInt_posDef
#print axioms Fawzi.A.gridShift_pos
#print axioms Fawzi.A.gridShift_cost
#print axioms Fawzi.A.pencilOrig_posDef

-- Fawzi.ASchur
#print axioms Fawzi.A.mainBlock_iff_schur
#print axioms Fawzi.A.schur_of_mainBlock
#print axioms Fawzi.A.mainBlock_of_zero_schur
#print axioms Fawzi.A.unit_of_zero_schur
#print axioms Fawzi.A.intertwine_of_zero_schur
#print axioms Fawzi.A.factor_of_zero_schur
#print axioms Fawzi.A.commute_of_zero_schur
#print axioms Fawzi.A.square_of_zero_schur
#print axioms Fawzi.A.trace_diagBlocks
#print axioms Fawzi.A.trace_gram
#print axioms Fawzi.A.equal_trace_of_factor
#print axioms Fawzi.A.cross_equation_of_square
#print axioms Fawzi.A.equal_trace_of_zero_schur
#print axioms Fawzi.A.block_squares_of_zero_schur
#print axioms Fawzi.A.half_trace_of_zero_schur
#print axioms Fawzi.A.cost_of_zero_schur

-- Fawzi.ASchurLocal
#print axioms Fawzi.A.intertwine_of_small_quadratic
#print axioms Fawzi.A.symmetric_of_small_zero_schur
#print axioms Fawzi.A.block_diagonal_of_small_zero_schur
#print axioms Fawzi.A.eventually_one_add_posDef
#print axioms Fawzi.A.eventually_zero_schur_structure

-- Fawzi.ASchurMinimum
#print axioms Fawzi.A.norm_le_trace_psd
#print axioms Fawzi.A.schur_strictFDerivAt
#print axioms Fawzi.A.trace_square_strictFDerivAt
#print axioms Fawzi.A.schur_minimum

-- Fawzi.ASupport
#print axioms Fawzi.A.displacement_bound
#print axioms Fawzi.A.supportGap_bound
#print axioms Fawzi.A.maximizing_tendsto
#print axioms Fawzi.A.projected_gap
#print axioms Fawzi.A.chart_gap
#print axioms Fawzi.A.contactChart_max
#print axioms Fawzi.A.direction_dot
#print axioms Fawzi.A.contactChart_support
#print axioms Fawzi.A.contactChart_arc

-- Fawzi.ATail
#print axioms Fawzi.A.abs_le_tailMaximum
#print axioms Fawzi.A.square_step
#print axioms Fawzi.A.SquareTail.dominates
#print axioms Fawzi.A.SquareTail.tailMaximum_eq
#print axioms Fawzi.A.SquareTail.step
#print axioms Fawzi.A.SquareTail.bound
#print axioms Fawzi.A.SquareTail.nonzero
#print axioms Fawzi.A.SquareTail.terminal
#print axioms Fawzi.A.SquareTail.ideal_bound
#print axioms Fawzi.A.SquareTail.leading_error
#print axioms Fawzi.A.SquareTail.cost
#print axioms Fawzi.A.SquareTail.cost_error
#print axioms Fawzi.A.SquareTail.local_sizes
#print axioms Fawzi.A.SquareTail.eventually_cost
#print axioms Fawzi.A.SquareTail.eventually_cost_of_tendsto
#print axioms Fawzi.A.SquareTail.cost_expansion

-- Fawzi.ATransverse
#print axioms Fawzi.A.initial_form_zero
#print axioms Fawzi.A.transverse_order

-- Fawzi.AValue
#print axioms Fawzi.A.exclude_distant_competitors
#print axioms Fawzi.A.gridCost_tendsto_zero
#print axioms Fawzi.A.original_value_expansion
#print axioms Fawzi.A.integer_value_expansion

-- Fawzi.BBirational
#print axioms Fawzi.B.pencil_birational_and_normal_rank
#print axioms Fawzi.B.pencil_birational

-- Fawzi.BBody
#print axioms Fawzi.B.pencil_realization
#print axioms Fawzi.B.pencil_body
#print axioms Fawzi.B.explicit_pencil_body

-- Fawzi.BBoundaryRelation
#print axioms Fawzi.B.relation_of_real_patch
#print axioms Fawzi.B.signedHomogenize_relation
#print axioms Fawzi.B.signedHomogenize_vanishes
#print axioms Fawzi.B.pencil_degreeBound_of_generator

-- Fawzi.BBranch
#print axioms Fawzi.B.signedChart_signedHomogenize
#print axioms Fawzi.B.complex_polynomial_split
#print axioms Fawzi.B.polarIdeal_ne_bot
#print axioms Fawzi.B.polarIdeal_le_chart
#print axioms Fawzi.B.chart_minimalPrime
#print axioms Fawzi.B.zariskiIrreducible_iff
#print axioms Fawzi.B.zeroLocus_maximal_of_minimalPrime
#print axioms Fawzi.B.branch_of_signedHomogenize
#print axioms Fawzi.B.signedHomogenize_not_dvd_X
#print axioms Fawzi.B.boundary_branch

-- Fawzi.BBranchPatch
#print axioms Fawzi.B.signedChart_real
#print axioms Fawzi.B.homogeneous_eval_chart
#print axioms Fawzi.B.homogeneous_eval_patch
#print axioms Fawzi.B.patch_vanishingIdeal
#print axioms Fawzi.B.pencil_real_patch_dense

-- Fawzi.BCast
#print axioms Fawzi.B.coefficientMatrix_map_complex
#print axioms Fawzi.B.projection_map_complex
#print axioms Fawzi.B.rank_factorization
#print axioms Fawzi.B.rank_map_complex

-- Fawzi.BCellMonomial
#print axioms Fawzi.B.cellMonomial_add
#print axioms Fawzi.B.cellMonomial_single
#print axioms Fawzi.B.cellMonomial_mem

-- Fawzi.BChart
#print axioms Fawzi.B.sum_isSymm
#print axioms Fawzi.B.cong_isSymm
#print axioms Fawzi.B.systemMatrix_mulVec
#print axioms Fawzi.B.sys_eq_iff
#print axioms Fawzi.B.continuous_systemMatrix
#print axioms Fawzi.B.continuous_read_cong
#print axioms Fawzi.B.systemSolution_iff
#print axioms Fawzi.B.continuousAt_systemSolution
#print axioms Fawzi.B.det_sys_ne_zero

-- Fawzi.BColoring
#print axioms Fawzi.B.Standard.chain_le
#print axioms Fawzi.B.Standard.rank_coloring
#print axioms Fawzi.B.Standard.coloring

-- Fawzi.BComplexPatch
#print axioms Fawzi.B.complex_annihilator_scalar
#print axioms Fawzi.B.pencil_patch_complex

-- Fawzi.BCompression
#print axioms Fawzi.B.centerIndex_injective
#print axioms Fawzi.B.mem_center_iff
#print axioms Fawzi.B.weighted_solve
#print axioms Fawzi.B.line_sum_exterior
#print axioms Fawzi.B.extend_line
#print axioms Fawzi.B.centerBlock_surjective
#print axioms Fawzi.B.centerBlock_injective_zero
#print axioms Fawzi.B.trace_centralMatrix_mul
#print axioms Fawzi.B.centralCompression_bijective
#print axioms Fawzi.B.centralCompression_traceZero_bijective

-- Fawzi.BCone
#print axioms Fawzi.B.rank_compression
#print axioms Fawzi.B.compressionDet_homogeneous
#print axioms Fawzi.B.compressionDet_eval
#print axioms Fawzi.B.compressionDet_vanishes

-- Fawzi.BConeFunctionField
#print axioms Fawzi.B.coneFunctionField_trdeg
#print axioms Fawzi.B.coneFunctionField_dimension

-- Fawzi.BConePrime
#print axioms Fawzi.B.eval_gramPullback
#print axioms Fawzi.B.gram_mem_symmetricRankCone
#print axioms Fawzi.B.vanishingIdeal_symmetricRankCone_eq_ker
#print axioms Fawzi.B.vanishingIdeal_symmetricRankCone_isPrime

-- Fawzi.BConeProjection
#print axioms Fawzi.B.traceForm_homogeneous
#print axioms Fawzi.B.traceForm_eval
#print axioms Fawzi.B.coneQuotient_eq_zero
#print axioms Fawzi.B.rankCone_of_homogeneous_relations
#print axioms Fawzi.B.cone_center_zero
#print axioms Fawzi.B.rankCone_projection_finite

-- Fawzi.BConeRational
#print axioms Fawzi.B.fractionRing_of_denominators
#print axioms Fawzi.B.coneRing_schur_denominators
#print axioms Fawzi.B.coneFunctionField_rational

-- Fawzi.BConeTrdeg
#print axioms Fawzi.B.schurCoordinates_aeval
#print axioms Fawzi.B.schurCoordinates_independent
#print axioms Fawzi.B.schurCoordinates_identity
#print axioms Fawzi.B.coneRing_domain
#print axioms Fawzi.B.coneRing_algebraic_schurCoordinates
#print axioms Fawzi.B.schurCoordinates_transcendenceBasis
#print axioms Fawzi.B.coneRing_trdeg

-- Fawzi.BCramer
#print axioms Fawzi.B.det_homogeneous
#print axioms Fawzi.B.cramer_homogeneous
#print axioms Fawzi.B.eval_cramer_of_solution
#print axioms Fawzi.B.homogeneous_cramer

-- Fawzi.BDehomogenize
#print axioms Fawzi.B.eval_signedChart
#print axioms Fawzi.B.signedChart_injective_homogeneous
#print axioms Fawzi.B.signedChart_totalDegree_le
#print axioms Fawzi.B.exists_signedChart_lift
#print axioms Fawzi.B.signedChart_totalDegree
#print axioms Fawzi.B.signedChart_irreducible

-- Fawzi.BDensity
#print axioms Fawzi.B.eq_zero_of_real_open
#print axioms Fawzi.B.cone_density

-- Fawzi.BDetDegree
#print axioms Fawzi.B.chooseTuple_insert
#print axioms Fawzi.B.chooseTuple_succ
#print axioms Fawzi.B.chooseTuple_prefix
#print axioms Fawzi.B.chooseTuple_degree
#print axioms Fawzi.B.chooseDetSum_plain
#print axioms Fawzi.B.chooseDetSum_self
#print axioms Fawzi.B.chooseDetSum_expand
#print axioms Fawzi.B.chooseDetSum_degree

-- Fawzi.BDimension
#print axioms Fawzi.B.upperLine_card_zero
#print axioms Fawzi.B.pencilIndex_card_exterior
#print axioms Fawzi.B.upperPositions_card
#print axioms Fawzi.B.upperPositions_center_card
#print axioms Fawzi.B.pencilIndex_card

-- Fawzi.BExterior
#print axioms Fawzi.B.outsideLine_subset
#print axioms Fawzi.B.outsideLine_card

-- Fawzi.BFacetDegree
#print axioms Fawzi.B.standardHilbert_natDegree_of_rank
#print axioms Fawzi.B.standardHilbert_coeff_of_rank
#print axioms Fawzi.B.Standard.card_le_pencil

-- Fawzi.BFinite
#print axioms Fawzi.B.homogeneous_mem_irrelevant_pow
#print axioms Fawzi.B.center_reduction_threshold
#print axioms Fawzi.B.component_mul_mem
#print axioms Fawzi.B.homogeneous_center_reduction
#print axioms Fawzi.B.projection_eventually_generated
#print axioms Fawzi.B.projection_finite

-- Fawzi.BFinitePencil
#print axioms Fawzi.B.pencil_center_misses_cone
#print axioms Fawzi.B.pencil_projection_finite

-- Fawzi.BFrame
#print axioms Fawzi.B.outerIndex_injective
#print axioms Fawzi.B.outerIndex_outside
#print axioms Fawzi.B.exists_outerIndex
#print axioms Fawzi.B.mul_outerFrame_apply
#print axioms Fawzi.B.outerFrame_orthonormal
#print axioms Fawzi.B.outerFrame_central_zero
#print axioms Fawzi.B.outerFrame_zero_iff
#print axioms Fawzi.B.outerFrame_gram
#print axioms Fawzi.B.outerFrame_posDef

-- Fawzi.BGenericRank
#print axioms Fawzi.B.normalMinor_eval
#print axioms Fawzi.B.normalMinor_homogeneous
#print axioms Fawzi.B.rank_of_compression
#print axioms Fawzi.B.cone_contains_full_rank
#print axioms Fawzi.B.full_rank_in_pencil_open
#print axioms Fawzi.B.pencil_normal_rank_le
#print axioms Fawzi.B.pencil_normal_rank_generic

-- Fawzi.BGram
#print axioms Fawzi.B.diagonal_gram
#print axioms Fawzi.B.symmetric_gram

-- Fawzi.BGramExpansion
#print axioms Fawzi.B.coneGram_cellMonomial
#print axioms Fawzi.B.coeff_coneGram_cellMonomial
#print axioms Fawzi.B.coeff_coneGram_ne_zero_iff

-- Fawzi.BGT
#print axioms Fawzi.B.det_row_diff
#print axioms Fawzi.B.sum_choose_interval
#print axioms Fawzi.B.gtCount_det
#print axioms Fawzi.B.gtCount_sum_det
#print axioms Fawzi.B.gt_det_normalization

-- Fawzi.BHilbert
#print axioms Fawzi.B.sourcePiece_eq_power
#print axioms Fawzi.B.imagePiece_eq_map
#print axioms Fawzi.B.imagePiece_mono
#print axioms Fawzi.B.sourcePiece_finite
#print axioms Fawzi.B.denominator_power
#print axioms Fawzi.B.denominator_uniform
#print axioms Fawzi.B.hilbert_shift

-- Fawzi.BHilbertCount
#print axioms Fawzi.B.standardExponent_finite
#print axioms Fawzi.B.mem_standardSupports
#print axioms Fawzi.B.standardExponent_card
#print axioms Fawzi.B.supportPolynomial_eval
#print axioms Fawzi.B.supportPolynomial_natDegree
#print axioms Fawzi.B.supportPolynomial_coeff
#print axioms Fawzi.B.standardHilbert_eval
#print axioms Fawzi.B.standardHilbert_natDegree
#print axioms Fawzi.B.standardHilbert_coeff

-- Fawzi.BHilbertImage
#print axioms Fawzi.B.homogeneous_finrank_choose
#print axioms Fawzi.B.homogeneous_kernel_image
#print axioms Fawzi.B.imagePiece_finrank

-- Fawzi.BHilbertLead
#print axioms Fawzi.B.normalized_polynomial_limit
#print axioms Fawzi.B.shifted_choose_limit
#print axioms Fawzi.B.cast_hypersurfaceHilbert
#print axioms Fawzi.B.hypersurfaceHilbert_limit
#print axioms Fawzi.B.hilbert_lead

-- Fawzi.BHilbertStandard
#print axioms Fawzi.B.coneHilbert_eq_card
#print axioms Fawzi.B.standardHilbert_eval_cone

-- Fawzi.BHoles
#print axioms Fawzi.B.Holes.prefixCount_le
#print axioms Fawzi.B.Holes.prefixCount_order
#print axioms Fawzi.B.Holes.order_lt_iff
#print axioms Fawzi.B.Holes.prefixCount_compl
#print axioms Fawzi.B.Holes.step_iff_prefix
#print axioms Fawzi.B.Holes.interlaces_iff_prefix
#print axioms Fawzi.B.Holes.step_iff_interlaces
#print axioms Fawzi.B.Holes.range_order
#print axioms Fawzi.B.Holes.full_step
#print axioms Fawzi.B.Holes.finite_paths
#print axioms Fawzi.B.Holes.subset_head
#print axioms Fawzi.B.Holes.card_head
#print axioms Fawzi.B.Holes.card_gaps
#print axioms Fawzi.B.Holes.mono_head
#print axioms Fawzi.B.Holes.head_lt
#print axioms Fawzi.B.Holes.image_head
#print axioms Fawzi.B.Holes.recover_row
#print axioms Fawzi.B.Holes.step_head
#print axioms Fawzi.B.Holes.step_iff_heads
#print axioms Fawzi.B.Holes.tail_interlaces
#print axioms Fawzi.B.Holes.holes_subset
#print axioms Fawzi.B.Holes.occupied_card
#print axioms Fawzi.B.Holes.step_of_interlaces
#print axioms Fawzi.B.Holes.head_prepend
#print axioms Fawzi.B.Holes.mem_children
#print axioms Fawzi.B.Holes.mono_child
#print axioms Fawzi.B.Holes.bounded_child
#print axioms Fawzi.B.Holes.paths_zero_subsingleton
#print axioms Fawzi.B.Holes.slice_zero_nonempty
#print axioms Fawzi.B.Holes.slice_card
#print axioms Fawzi.B.Holes.gapSet_eq_iff
#print axioms Fawzi.B.pathRows_card

-- Fawzi.BHomogenize
#print axioms Fawzi.B.signedHomogenize_homogeneous
#print axioms Fawzi.B.signedHomogenize_eval
#print axioms Fawzi.B.signedHomogenize_real_eval
#print axioms Fawzi.B.signedHomogenize_ne_zero
#print axioms Fawzi.B.signedHomogenize_totalDegree

-- Fawzi.BIndependent
#print axioms Fawzi.B.columnMultiplicity_apply
#print axioms Fawzi.B.mem_columnMultiplicity
#print axioms Fawzi.B.sum_columnMultiplicity
#print axioms Fawzi.B.sum_columnCost
#print axioms Fawzi.B.gramExponent_endpoint
#print axioms Fawzi.B.Standard.nested_columns
#print axioms Fawzi.B.Standard.separating_term
#print axioms Fawzi.B.standard_linearIndependent
#print axioms Fawzi.B.standard_degree_linearIndependent

-- Fawzi.BKernel
#print axioms Fawzi.B.upper_support_large
#print axioms Fawzi.B.hitRows_large
#print axioms Fawzi.B.hitRows_le_rank
#print axioms Fawzi.B.rank_gt_of_momentZero

-- Fawzi.BMaximalCount
#print axioms Fawzi.B.pathRows_card_chooseDetSum
#print axioms Fawzi.B.maximal_card_chooseDetSum
#print axioms Fawzi.B.maximal_card_chooseDetSum_of_le

-- Fawzi.BMoment
#print axioms Fawzi.B.mem_upperLine_iff
#print axioms Fawzi.B.weight_ne_zero
#print axioms Fawzi.B.weighted_unique

-- Fawzi.BNormal
#print axioms Fawzi.B.quadratic_chain_rule
#print axioms Fawzi.B.quadratic_tangent
#print axioms Fawzi.B.normal_homogeneous
#print axioms Fawzi.B.normal_eval
#print axioms Fawzi.B.normal_isSymm
#print axioms Fawzi.B.annihilate_of_trace_variations
#print axioms Fawzi.B.congruence_expand
#print axioms Fawzi.B.normal_mul_congruence
#print axioms Fawzi.B.normal_mul_factor
#print axioms Fawzi.B.normal_mul

-- Fawzi.BNormalRank
#print axioms Fawzi.B.full_gram_eventually
#print axioms Fawzi.B.gram_cast
#print axioms Fawzi.B.exists_real_normal_rank
#print axioms Fawzi.B.exists_normal_rank

-- Fawzi.Body
#print axioms Fawzi.isOpen_posDef_of_isSymm
#print axioms Fawzi.continuous_affineMatrix
#print axioms Fawzi.isSymm_affineMatrix
#print axioms Fawzi.zero_mem_interior_spectrahedron
#print axioms Fawzi.isClosed_spectrahedron
#print axioms Fawzi.isCompact_spectrahedron_of_no_ray
#print axioms Fawzi.eq_zero_of_posSemidef_trace_zero
#print axioms Fawzi.body_of_trace_zero

-- Fawzi.BOpen
#print axioms Fawzi.B.rank_sum_le
#print axioms Fawzi.B.rank_ge_of_augmented
#print axioms Fawzi.B.psd_of_augmented
#print axioms Fawzi.B.continuous_moveFrame
#print axioms Fawzi.B.moveFrame_base
#print axioms Fawzi.B.moveFrame_mul
#print axioms Fawzi.B.annihilator_iff
#print axioms Fawzi.B.homogeneous_unique
#print axioms Fawzi.B.unique_annihilator
#print axioms Fawzi.B.open_augmented
#print axioms Fawzi.B.gram_trace_eventually
#print axioms Fawzi.B.real_open_patch

-- Fawzi.BPairing
#print axioms Fawzi.B.EdgePair.mass_comm
#print axioms Fawzi.B.EdgePair.mass_add
#print axioms Fawzi.B.EdgePair.mass_sum
#print axioms Fawzi.B.EdgePair.margin
#print axioms Fawzi.B.EdgePair.tail_head
#print axioms Fawzi.B.EdgePair.inclusion_exclusion
#print axioms Fawzi.B.EdgePair.extremal
#print axioms Fawzi.B.EdgePair.threshold_bound
#print axioms Fawzi.B.EdgePair.val_decomp
#print axioms Fawzi.B.EdgePair.cost_identity
#print axioms Fawzi.B.EdgePair.atom_decomp
#print axioms Fawzi.B.EdgePair.recover_margin
#print axioms Fawzi.B.EdgePair.recover_atom
#print axioms Fawzi.B.EdgePair.atom_count
#print axioms Fawzi.B.EdgePair.recover
#print axioms Fawzi.B.pairing_optimal

-- Fawzi.BPatch
#print axioms Fawzi.B.pencil_patch_full
#print axioms Fawzi.B.pencil_patch
#print axioms Fawzi.B.pencil_patch_unique

-- Fawzi.BPathBound
#print axioms Fawzi.B.mem_layerRows
#print axioms Fawzi.B.layerRows_subset_range
#print axioms Fawzi.B.card_eq_sum_layerRows
#print axioms Fawzi.B.Standard.layerRows_card_le
#print axioms Fawzi.B.sum_min_layer
#print axioms Fawzi.B.Standard.card_le
#print axioms Fawzi.B.Standard.layerRows_card_eq
#print axioms Fawzi.B.Standard.pathRows

-- Fawzi.BPaths
#print axioms Fawzi.B.mem_supportOfLayers
#print axioms Fawzi.B.supportOfLayers_layerRows
#print axioms Fawzi.B.layerRows_supportOfLayers
#print axioms Fawzi.B.PathRows.compare
#print axioms Fawzi.B.PathRows.standard
#print axioms Fawzi.B.PathRows.card_eq
#print axioms Fawzi.B.maximal_iff_pathRows

-- Fawzi.BPencil
#print axioms Fawzi.B.lineMatrix_isSymm
#print axioms Fawzi.B.centralMatrix_isSymm
#print axioms Fawzi.B.constantMatrix_isSymm
#print axioms Fawzi.B.rawMatrix_isSymm
#print axioms Fawzi.B.directionMatrix_isSymm
#print axioms Fawzi.B.trace_firstLine
#print axioms Fawzi.B.trace_directionMatrix
#print axioms Fawzi.B.constantMatrix_integer
#print axioms Fawzi.B.rawMatrix_integer
#print axioms Fawzi.B.directionMatrix_integer
#print axioms Fawzi.B.constantMatrix_eq_vandermonde
#print axioms Fawzi.B.constantMatrix_posDef

-- Fawzi.BPencilBasis
#print axioms Fawzi.B.lineSlot_sum
#print axioms Fawzi.B.outside_coefficient_sum
#print axioms Fawzi.B.line_coefficients_zero
#print axioms Fawzi.B.trace_centralMatrix_ne_zero
#print axioms Fawzi.B.exteriorZero_injective
#print axioms Fawzi.B.directionMatrix_linearIndependent

-- Fawzi.BPencilBirational
#print axioms Fawzi.B.pencil_inverse_denominator
#print axioms Fawzi.B.pencil_inverse_fraction_ring
#print axioms Fawzi.B.pencil_functionField_of_inverse
#print axioms Fawzi.B.pencil_functionField
#print axioms Fawzi.B.pencil_functionField_rational

-- Fawzi.BPencilBranch
#print axioms Fawzi.B.pencil_branch_of_generator

-- Fawzi.BPencilClosed
#print axioms Fawzi.B.pencilCoordinates_integral
#print axioms Fawzi.B.pencil_point_lifts
#print axioms Fawzi.B.pencil_image_iff
#print axioms Fawzi.B.pencil_closed_image

-- Fawzi.BPencilEquation
#print axioms Fawzi.B.relation_components_of_scaling
#print axioms Fawzi.B.pencil_relation_component
#print axioms Fawzi.B.pencil_has_homogeneous_relation
#print axioms Fawzi.B.pencil_equation

-- Fawzi.BPencilExact
#print axioms Fawzi.B.projection_zero_of_mem_momentKernel
#print axioms Fawzi.B.mem_momentKernel_iff
#print axioms Fawzi.B.coefficientMatrix_isSymm
#print axioms Fawzi.B.coefficientMatrix_linearIndependent
#print axioms Fawzi.B.mem_pencilSpace_iff
#print axioms Fawzi.B.trace_slice_iff

-- Fawzi.BPencilHilbert
#print axioms Fawzi.B.pencilCoordinates_eval
#print axioms Fawzi.B.pencilForms_eval
#print axioms Fawzi.B.pencilCoordinates_eq_zero
#print axioms Fawzi.B.pencilCoordinates_eq_mul
#print axioms Fawzi.B.pencil_hilbert_shift

-- Fawzi.BPencilRecovery
#print axioms Fawzi.B.dense_pencil_open
#print axioms Fawzi.B.projective_unique_of_cramer
#print axioms Fawzi.B.pencil_inverse_of_normal

-- Fawzi.BPencilRelation
#print axioms Fawzi.B.independent_after_deleting
#print axioms Fawzi.B.pencil_independent_after_deleting
#print axioms Fawzi.B.pencil_principal_homogeneous_relation

-- Fawzi.BPreserve
#print axioms Fawzi.B.pencilHilbert_of_principal
#print axioms Fawzi.B.pencil_degree_of_shift
#print axioms Fawzi.B.pencil_degree_preserved

-- Fawzi.BPreserveCount
#print axioms Fawzi.B.pencil_degree_card_of_normal
#print axioms Fawzi.B.pencil_degree_card
#print axioms Fawzi.B.pencil_equation_with_degree_card

-- Fawzi.BPrincipal
#print axioms Fawzi.B.relation_dvd_aux
#print axioms Fawzi.B.relation_dvd
#print axioms Fawzi.B.principal_relation
#print axioms Fawzi.B.radialPolynomial_homogeneous
#print axioms Fawzi.B.radialPolynomial_coeff
#print axioms Fawzi.B.homogeneous_of_dvd
#print axioms Fawzi.B.nonzero_generic_partial
#print axioms Fawzi.B.principal_homogeneous_relation

-- Fawzi.BProduct
#print axioms Fawzi.B.degreeProduct_pos
#print axioms Fawzi.B.degreeProduct_square_lower
#print axioms Fawzi.B.degreeProduct_bound_split
#print axioms Fawzi.B.degreeProduct_bound
#print axioms Fawzi.B.nat_bound_of_degreeProduct_le
#print axioms Fawzi.B.degreeProduct_factorial
#print axioms Fawzi.B.degreeProduct_binomial

-- Fawzi.BProjection
#print axioms Fawzi.B.trace_mul_eq_zero_of_directionSpace
#print axioms Fawzi.B.trace_mul_eq_zero_of_removeTrace
#print axioms Fawzi.B.momentZero_of_projection_zero
#print axioms Fawzi.B.trace_central_zero_of_projection_zero

-- Fawzi.BProjectionDefs
#print axioms Fawzi.B.projection_apply
#print axioms Fawzi.B.projection_none
#print axioms Fawzi.B.projection_some
#print axioms Fawzi.B.trace_lineMatrix_mul

-- Fawzi.BProjectiveChart
#print axioms Fawzi.B.pencil_chart_cover
#print axioms Fawzi.B.pencil_chart_normalize
#print axioms Fawzi.B.pencil_chart_ratio
#print axioms Fawzi.B.chartCoordinates_self
#print axioms Fawzi.B.chartCoordinates_adjoin
#print axioms Fawzi.B.pencil_projective_chart_finite

-- Fawzi.BRankDegree
#print axioms Fawzi.B.chooseDetSum_product
#print axioms Fawzi.B.maximal_count_product
#print axioms Fawzi.B.pencil_degree_product
#print axioms Fawzi.B.symmetric_cone_degree

-- Fawzi.BReal
#print axioms Fawzi.B.trace_affine_polar
#print axioms Fawzi.B.gram_frontier_of_contact

-- Fawzi.BRealEquation
#print axioms Fawzi.B.pencil_conjugate_relation
#print axioms Fawzi.B.real_coefficients_of_normalized
#print axioms Fawzi.B.pencil_real_equation

-- Fawzi.BRecovery
#print axioms Fawzi.B.normal_kernel_trivial
#print axioms Fawzi.B.unique_of_normal
#print axioms Fawzi.B.Recovery.coefficients_homogeneous
#print axioms Fawzi.B.Recovery.rightSide_homogeneous
#print axioms Fawzi.B.Recovery.eval_coefficients
#print axioms Fawzi.B.Recovery.full_column_rank
#print axioms Fawzi.B.Recovery.is_solution
#print axioms Fawzi.B.recover_of_normal

-- Fawzi.BRootProduct
#print axioms Fawzi.B.eval_degreeProduct_of_roots

-- Fawzi.BSchurChart
#print axioms Fawzi.B.schurBlock_isSymm
#print axioms Fawzi.B.schurColumns_read
#print axioms Fawzi.B.schurBlock_read
#print axioms Fawzi.B.read_of_schurColumns
#print axioms Fawzi.B.schur_completion
#print axioms Fawzi.B.schur_adjugate_identity
#print axioms Fawzi.B.schurDenominator_eval
#print axioms Fawzi.B.schurDenominator_ne_zero
#print axioms Fawzi.B.schurNumerator_eval

-- Fawzi.BSlice
#print axioms Fawzi.B.mem_trace_slice
#print axioms Fawzi.B.trace_centralMatrix_pos
#print axioms Fawzi.B.central_witness

-- Fawzi.BSpaceDimension
#print axioms Fawzi.B.upperPositionCoordinates_bijective
#print axioms Fawzi.B.finrank_symmetricSpace
#print axioms Fawzi.B.finrank_symmetricTraceZero
#print axioms Fawzi.B.finrank_momentSpace
#print axioms Fawzi.B.finrank_momentKernel

-- Fawzi.BSpan
#print axioms Fawzi.B.removeTrace_apply
#print axioms Fawzi.B.removeTrace_raw_mem
#print axioms Fawzi.B.removeTrace_line_mem
#print axioms Fawzi.B.zeroth_line_mem
#print axioms Fawzi.B.constantMatrix_eq_sum
#print axioms Fawzi.B.removeTrace_constant_mem
#print axioms Fawzi.B.trace_constantMatrix_ne_zero

-- Fawzi.BStraighten
#print axioms Fawzi.B.cellMonomial_mem_span_standard
#print axioms Fawzi.B.sourcePiece_eq_span_standard

-- Fawzi.BWDet
#print axioms Fawzi.B.sort_insert_upper
#print axioms Fawzi.B.wedgeSum_powersetCard
#print axioms Fawzi.B.chooseVector_anticomm
#print axioms Fawzi.B.chooseVector_sq_zero
#print axioms Fawzi.B.chooseVectorPoly_eval
#print axioms Fawzi.B.chooseTop_apply
#print axioms Fawzi.B.chooseTop_wedgeSum

-- Fawzi.BWedge
#print axioms Fawzi.B.wedgeSum_add
#print axioms Fawzi.B.wedgeSum_one_anticommute
#print axioms Fawzi.B.wedgeSum_two_commute
#print axioms Fawzi.B.wedgeSum_mul_one
#print axioms Fawzi.B.wedgeSum_odd
#print axioms Fawzi.B.wedgeSum_mul_two
#print axioms Fawzi.B.wedgeSum_even

-- Fawzi.BWedgeDefs
#print axioms Fawzi.B.wedgeSum_zero
#print axioms Fawzi.B.wedgeSum_zero_succ
#print axioms Fawzi.B.wedgeSum_succ_succ
#print axioms Fawzi.B.wedgeSum_eq_zero_of_lt

-- Fawzi.BWPoly
#print axioms Fawzi.B.poly_eq_of_nat_eval_eq
#print axioms Fawzi.B.natEvalHom_apply
#print axioms Fawzi.B.poly_nat_eval_mul
#print axioms Fawzi.B.poly_nat_eval_pow
#print axioms Fawzi.B.poly_nat_eval_comp
#print axioms Fawzi.B.wedgePoly_zero
#print axioms Fawzi.B.wedgePoly_eval
#print axioms Fawzi.B.wedgePoly_succ
#print axioms Fawzi.B.wedgePoly_odd
#print axioms Fawzi.B.wedgePoly_even
#print axioms Fawzi.B.wedgePoly_reverse

-- Fawzi.BWPrefix
#print axioms Fawzi.B.wedgePrefix_eval
#print axioms Fawzi.B.wedgePrefix_degree

-- Fawzi.BWRoots
#print axioms Fawzi.B.translateW_nat
#print axioms Fawzi.B.translateW_zero
#print axioms Fawzi.B.translateW_step
#print axioms Fawzi.B.translateW_back
#print axioms Fawzi.B.wedge_origin
#print axioms Fawzi.B.wedge_even_order
#print axioms Fawzi.B.wedge_zero_order
#print axioms Fawzi.B.wedge_order

-- Fawzi.BWTransfer
#print axioms Fawzi.B.eval_scalar_mul
#print axioms Fawzi.B.eval_scalar_pow
#print axioms Fawzi.B.eval_scalar_comp
#print axioms Fawzi.B.exists_eval_linear
#print axioms Fawzi.B.transfer_root_power

-- Fawzi.Dual
#print axioms Fawzi.trace_affine_mul
#print axioms Fawzi.continuous_dualMap
#print axioms Fawzi.convex_dualCut
#print axioms Fawzi.convex_dualImage
#print axioms Fawzi.bipolar_subset
#print axioms Fawzi.hermitian_affine
#print axioms Fawzi.polar_dualImage
#print axioms Fawzi.polar_spectrahedron
#print axioms Fawzi.dual_certificate

-- Fawzi.DualPSD
#print axioms Fawzi.psd_factor
#print axioms Fawzi.trace_psd_mul_factor_nonneg
#print axioms Fawzi.trace_psd_mul_nonneg
#print axioms Fawzi.complement_of_trace_zero
#print axioms Fawzi.trace_pd_mul_pos
#print axioms Fawzi.isCompact_dualCut

-- Fawzi.GenericPoint
#print axioms Fawzi.extend_derivation_etale
#print axioms Fawzi.derivation_of_basis
#print axioms Fawzi.derivation_of_independent
#print axioms Fawzi.independent_in_field
#print axioms Fawzi.exists_generic_derivations

-- Fawzi.KKTEquation
#print axioms Fawzi.derivation_matrix_product
#print axioms Fawzi.derivation_tangent
#print axioms Fawzi.impossible_generic_contact
#print axioms Fawzi.dependent_of_contact
#print axioms Fawzi.hasEquation_of_certificates
#print axioms Fawzi.hasEquation_of_posDef

-- Fawzi.Minimum
#print axioms Fawzi.HasEquation.least
#print axioms Fawzi.Verified.minimum

-- Fawzi.RouteA
#print axioms Fawzi.A.degreeOrig
#print axioms Fawzi.A.degreeInt
#print axioms Fawzi.A.verifiedOrig
#print axioms Fawzi.A.verifiedInt
#print axioms Fawzi.A.all_orders_original
#print axioms Fawzi.A.all_orders_integer

-- Fawzi.RouteB
#print axioms Fawzi.B.exact_branch
#print axioms Fawzi.B.degree_of_pencil
#print axioms Fawzi.B.verified

-- Fawzi.Support
#print axioms Fawzi.support_attained
#print axioms Fawzi.dotProduct_le_support
#print axioms Fawzi.continuous_support
#print axioms Fawzi.mem_polar_iff
#print axioms Fawzi.frontier_polar_of_contact
#print axioms Fawzi.mem_frontier_polar_iff
#print axioms Fawzi.normalize_mem_frontier_polar
