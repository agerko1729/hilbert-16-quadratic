import Problem261
import ClosedEvents261
import SourceLower261
import NodeChamber261
import NodalRegular261
import TurnNode261
import Germ261
import Config261
import SimpleLimit261
import PivotRay261
import ShiLower261
import EmptySingle261
import Split261
import FocusAccess261
import Dual261
import SectorLower261
import Sum145261
import Unfold261
import LineInvariant261
import Sum209261
import EmptyFirst261
import TwinCount261
import TrioCount261
import TieDuration261
import OffsetNest261
import SingleBoth261
import Sum225261
import Sum261261
import TripleCount261
import ExactIff261
import ExactRest261
import TestFirst261
import TestFree261
import WheelCompareOn261
import WheelObstruction261
import BautinSeven261
import BautinOrbit261
import ExteriorGerm261
import EndpointBand261
import BinestExact261
import EllipticAccess261
import SecClean261
import OneNarrow261
import BautinEight261
import OvalRecover261
import OvalTube261
import SecRow261
import SecCaseOne261
import SecRepresent261
import AscendOther261
import DuplexStamp261
import DuplexSurvival261
import DuplexMembers261
import SecDown261
import OvalConnect261
import SecTwoRow261
import AscendEight261
import OvalSecondary261
import AscendMixedExclusion261
import AscendApex261
import DuplexCover261
import DuplexOutline261
import SctResLift261
import DuplexPortWitness261
import AscendMixedSafe261
import SctCovers261
import VaultWeak261
import VaultRow261
import FlankMean261
import SctCutPass261
import ExactThreeBounds261
import BendRow261
import CrowdSame261
import CrowdBow261
import AscendShelfVariation261
import AscendPressStop261
import SctGlideEnd261
import SctStrongLimit261
import SctJumpClose261
import SingleLimit261
import SingleMain261
import SctJumpSide261
import SingleReduce261
import AscendShelfLanding261
import SctJumpPersist261
import CrowdDescending261
import CrowdThickness261
import RichArea261
import CrowdNormalizedSix261
import RichRow261
import CrowdQuarter261
import AscendBasinSeptic261
import AscendBasinFirm261
import AscendBasinOpp261
import StrandPanel261
import StrandDescent261
import SectorOneRest261
import HoldPrime261
import HoldTraced261
import AscendBasinTrack261
import AscendBasinSpeed261
import AscendBasinCarry261
import StrandCatch261
import HoldReach261
import AscendBasinLand261
import StrandPairEnd261
import AscendDuetCap261
import HoldView261
import AscendDuets261
import SkiesBoth261
import SkiesEastern261
import ReedSingleEnd261
import ExactTwoBounds261
import WallEnergy261
import SkiesWestern261
import ShoalQuint261
import CoveTerminal261
import LastRows261
import SkiesMiddleFinite261
import CoveEnd261
import ShoalAccess261
import LastGap261
import TridentTight261
import SkiesMiddlePaired261
import SkiesMiddleBasin261
import ShoalRow261
import InletFloor261
import InletDemand261
import AscendValeBroad261
import AscendValeGlobal261
import SkiesMiddleDouble261
import InletBay261
import AscendValeSafe261
import AscendValeChallenge261
import CrestGap261
import CrestRemaining261
import SkiesLineChange261
import SkiesLandings261
import AscendDuneShared261
import AscendDuneRows261
import AscendDuneDrySink261
import AscendDuneSinkWeak261
import LagoonSunset261
import SkiesJetSink261
import JettyContacts261
import JettyDoubleAccess261
import AscendDuneHarbor261
import LagoonSame261
import SkiesCoastShear261
import SkiesCoastArrival261
import LagunaEmber261
import LagunaRally261
import AscendDuneGullyEnd261
import DeltaBay261
import ReefRecruit261
import CorkCounts261
import CorkBelow261
import CorkWeak261
import AscendDuneCourseEnds261
import AscendDuneArchPort261
import SkiesGustExtra261
import SkiesEchoPort261
import CrestSix261
import AscendDuneKnitLanding261
import SkiesHavenBasis261
import SurgeRide261
import SurgeDirect261
import AscendDuneKnitEnd261
import SpringAccess261
import MarinaPort261
import BeaconShift261
import BeaconPilot261
import SkiesBirchSource261
import AscendDunePitchEnd261
import HingeRoute261
import SkiesLarchSink261
import QuayEnd261
import AscendDuneKnobEnd261
import HingeGustStrict261
import HingeGustSheet261
import PorticoColour261
import SkiesAshWall261
import SkiesYewPressure261
import AscendDuneSplashFlow261
import AscendDuneSplashLight261
import AscendDuneBoomEnd261
import CrestFive261
import PorticoFilmEnd261
import PorticoRise261
import SkiesRowanWeak261
import AscendDunePondEnd261
import CrestFour261
import ZephyrGlenHome261
import AscendDuneBraidLimit261
import AscendDuneRillEnd261
import SkiesHollyUnique261
import PorticoPennEnd261
import ZephyrCoveEnd261
import AscendDunePlateauEnd261
import SkiesHazelReduction261
import PorticoSummit261
import CrestLastTwo261
import ZephyrWaveBuffer261
import ZephyrDikeAdvance261
import Exact261
import ChambersByCount261
import ChambersLastTable261
import IntegralCoverage261
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut mods : NameSet := {}
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if mod.toString.endsWith "261" then
        mods := mods.insert mod
        let axs ← collectAxioms n
        for a in axs do
          unless #[`propext,`Quot.sound,`Classical.choice].contains a do
            throwError "{n} uses {a}"
        if ci.isTheorem then
          thms := thms + 1
        count := count + 1
  logInfo m!"Checked {count} declarations including {thms} theorems from {mods.toList.length} modules."

set_option pp.fullNames true
#print Chambers.Coeff
#print Chambers.Plane
#print Chambers.Space
#print Chambers.hom
#print Chambers.vel
#print Chambers.ang
#print Chambers.turn
#print Chambers.det
#print Chambers.tr
#print Chambers.disk
#print Chambers.radial
#print Chambers.compact
#print Chambers.badFinite
#print Chambers.badInfinity
#print Chambers.saddle
#print Chambers.Trajectory
#print Chambers.ClosedOrbit
#print Chambers.neutral
#print Chambers.edge
#print Chambers.circuit
#print Chambers.events
#print Chambers.discriminant
#print Chambers.U
#print Chambers.B2
#print Chambers.ExactCount
#print Chambers.sphereOrbits
#print Chambers.countLevel
#print Chambers.countComponents
#print Chambers.distribution
#print Chambers.integralField
#check @Chambers.exact261
#print axioms Chambers.exact261
#check @Chambers.components261
#print axioms Chambers.components261
#check @Chambers.enumeration261
#print axioms Chambers.enumeration261
#check @Chambers.Last.singles_exact
#print axioms Chambers.Last.singles_exact
#check @Chambers.Last.doubles_exact
#print axioms Chambers.Last.doubles_exact
#check @Chambers.levelEquiv
#print axioms Chambers.levelEquiv
#check @Chambers.components_by_count
#print axioms Chambers.components_by_count
#check @Chambers.level_components_by_count
#print axioms Chambers.level_components_by_count
#check @Chambers.ByCount.at_zero
#print axioms Chambers.ByCount.at_zero
#check @Chambers.ByCount.at_one
#print axioms Chambers.ByCount.at_one
#check @Chambers.ByCount.at_two
#print axioms Chambers.ByCount.at_two
#check @Chambers.ByCount.at_three
#print axioms Chambers.ByCount.at_three
#check @Chambers.ByCount.at_four
#print axioms Chambers.ByCount.at_four
#check @Chambers.joined_integral
#print axioms Chambers.joined_integral
#check @Chambers.integral_coverage261
#print axioms Chambers.integral_coverage261
#print Chambers.Affine.family
#print Chambers.Affine.sizes
#print Chambers.Affine.sourceFields
#print Chambers.Affine.emptySubset
#print Chambers.Affine.equalCounts
#print Chambers.Affine.unequalCounts
#print Chambers.Affine.parameterDomain
#print Chambers.Affine.cyclic
#print Chambers.Affine.cyclicSets
#print Chambers.Affine.countEmpty
#print Chambers.Affine.plusCount
#print Chambers.Affine.minusCount

#check @Chambers.Return.neutral_iff_return
#print axioms Chambers.Return.neutral_iff_return
#check @Chambers.sphere_count_eq
#print axioms Chambers.sphere_count_eq
#check @Chambers.sphere_bound
#print axioms Chambers.sphere_bound
#check @Chambers.Limit.circuit_of_long
#print axioms Chambers.Limit.circuit_of_long
#check @Chambers.Limit.local_period_bound
#print axioms Chambers.Limit.local_period_bound
#check @Chambers.Limit.compact_cycles
#print axioms Chambers.Limit.compact_cycles
#check @Chambers.Limit.capture
#print axioms Chambers.Limit.capture
#check @Chambers.Limit.circuit_limit
#print axioms Chambers.Limit.circuit_limit
#check @Chambers.regular_iff
#print axioms Chambers.regular_iff
#check @Chambers.closed_events
#print axioms Chambers.closed_events
#check @Chambers.Capture.count_constant
#print axioms Chambers.Capture.count_constant
#check @Chambers.Capture.mark_constant
#print axioms Chambers.Capture.mark_constant
#check @Chambers.Nonfocal.near
#print axioms Chambers.Nonfocal.near
#check @Chambers.Nonfocal.regular
#print axioms Chambers.Nonfocal.regular
#check @Chambers.profile_mem
#print axioms Chambers.profile_mem
#check @Chambers.allProfiles_card
#print axioms Chambers.allProfiles_card
#check @Chambers.gradient_lower_bound
#print axioms Chambers.gradient_lower_bound
#check @Chambers.Affine.empty_fifteen
#print axioms Chambers.Affine.empty_fifteen
#check @Chambers.exactly_three_without_positive
#print axioms Chambers.exactly_three_without_positive
#check @Chambers.Node.exactly_six_meeting_node
#print axioms Chambers.Node.exactly_six_meeting_node
#check @Chambers.Node.exactly_nine_meeting_zero_or_node
#print axioms Chambers.Node.exactly_nine_meeting_zero_or_node
#check @Chambers.Affine.expand_surjective
#print axioms Chambers.Affine.expand_surjective
#check @Chambers.Affine.UpperEverywhere.expand_bijective
#print axioms Chambers.Affine.UpperEverywhere.expand_bijective
#check @Chambers.Affine.count_decomposition
#print axioms Chambers.Affine.count_decomposition
#check @Chambers.Affine.plus_bijective
#print axioms Chambers.Affine.plus_bijective
#check @Chambers.Affine.minus_equiv
#print axioms Chambers.Affine.minus_equiv
#check @Chambers.Affine.normalized_count
#print axioms Chambers.Affine.normalized_count
#check @Chambers.Affine.exact_of_normalized
#print axioms Chambers.Affine.exact_of_normalized
#check @Chambers.Limit.simple_period_bound
#print axioms Chambers.Limit.simple_period_bound
#check @Chambers.Limit.simple_capture
#print axioms Chambers.Limit.simple_capture
#check @Chambers.Limit.simple_no_circuit
#print axioms Chambers.Limit.simple_no_circuit
#check @Chambers.Capture.upper
#print axioms Chambers.Capture.upper
#check @Chambers.Network.Pivot.ray
#print axioms Chambers.Network.Pivot.ray
#check @Chambers.ShiGeometry.twenty_seven
#print axioms Chambers.ShiGeometry.twenty_seven
#check @Chambers.Affine.emptyPart_first_two
#print axioms Chambers.Affine.emptyPart_first_two
#check @Chambers.Hopf.Clean.near
#print axioms Chambers.Hopf.Clean.near
#check @Chambers.Hopf.Clean.splitting
#print axioms Chambers.Hopf.Clean.splitting
#check @Chambers.Hopf.Dual.near
#print axioms Chambers.Hopf.Dual.near
#check @Chambers.Dulac.Certificate.no_circuit
#print axioms Chambers.Dulac.Certificate.no_circuit
#check @Chambers.Dulac.Certificate.no_orbit
#print axioms Chambers.Dulac.Certificate.no_orbit
#check @Chambers.Double.Witness.lower
#print axioms Chambers.Double.Witness.lower
#check @Chambers.Extreme.Bound.no_circuit
#print axioms Chambers.Extreme.Bound.no_circuit
#check @Chambers.Extreme.Bound.no_orbit
#print axioms Chambers.Extreme.Bound.no_orbit
#check @Chambers.Extreme.Witness.empty_lower
#print axioms Chambers.Extreme.Witness.empty_lower
#check @Chambers.Extreme.Witness.lower
#print axioms Chambers.Extreme.Witness.lower
#check @Chambers.Sector.invariant
#print axioms Chambers.Sector.invariant
#check @Chambers.Sector.realized
#print axioms Chambers.Sector.realized
#check @Chambers.Sector.eleven
#print axioms Chambers.Sector.eleven
#check @Chambers.Sector.lower
#print axioms Chambers.Sector.lower
#check @Chambers.Hopf.quintic
#print axioms Chambers.Hopf.quintic
#check @Chambers.Hopf.septic
#print axioms Chambers.Hopf.septic
#check @Chambers.OneOrbit.one
#print axioms Chambers.OneOrbit.one
#check @Chambers.OneOrbit.three
#print axioms Chambers.OneOrbit.three
#check @Chambers.Beam.Test.no_orbit
#print axioms Chambers.Beam.Test.no_orbit
#check @Chambers.Wall.angular_ne
#print axioms Chambers.Wall.angular_ne
#check @Chambers.Wall.rotation_ne
#print axioms Chambers.Wall.rotation_ne
#check @Chambers.Wall.dual_ne
#print axioms Chambers.Wall.dual_ne
#check @Chambers.Chart.empty_lower
#print axioms Chambers.Chart.empty_lower
#check @Chambers.Dual.seven_plus
#print axioms Chambers.Dual.seven_plus
#check @Chambers.Dual.four_minus
#print axioms Chambers.Dual.four_minus
#check @Chambers.lower145
#print axioms Chambers.lower145
#check @Chambers.Line.Shape.attracts
#print axioms Chambers.Line.Shape.attracts
#check @Chambers.Line.Shape.repels
#print axioms Chambers.Line.Shape.repels
#check @Chambers.Line.invariant.bound
#print axioms Chambers.Line.invariant.bound
#check @Chambers.exactly_fifteen_empty_first
#print axioms Chambers.exactly_fifteen_empty_first
#check @Chambers.Trio.two_sources
#print axioms Chambers.Trio.two_sources
#check @Chambers.Trio.two_sinks
#print axioms Chambers.Trio.two_sinks
#check @Chambers.Twin.large_sources
#print axioms Chambers.Twin.large_sources
#check @Chambers.Twin.large_sinks
#print axioms Chambers.Twin.large_sinks
#check @Chambers.Twin.small_sources
#print axioms Chambers.Twin.small_sources
#check @Chambers.Twin.small_sinks
#print axioms Chambers.Twin.small_sinks
#check @Chambers.Single.counts
#print axioms Chambers.Single.counts
#check @Chambers.Signs.aux_ne
#print axioms Chambers.Signs.aux_ne
#check @Chambers.Signs.invariant
#print axioms Chambers.Signs.invariant
#check @Chambers.Signs.code_center
#print axioms Chambers.Signs.code_center
#check @Chambers.Pairs.One.bound
#print axioms Chambers.Pairs.One.bound
#check @Chambers.Pairs.Ten.bound
#print axioms Chambers.Pairs.Ten.bound
#check @Chambers.plus_thirteen
#print axioms Chambers.plus_thirteen
#check @Chambers.minus_twenty_four
#print axioms Chambers.minus_twenty_four
#check @Chambers.lower209
#print axioms Chambers.lower209
#check @Chambers.Offset.Shape.nest
#print axioms Chambers.Offset.Shape.nest
#check @Chambers.Tie.Shape.attracts
#print axioms Chambers.Tie.Shape.attracts
#check @Chambers.Tie.Shape.repels
#print axioms Chambers.Tie.Shape.repels
#check @Chambers.Pairs.pair19
#print axioms Chambers.Pairs.pair19
#check @Chambers.Pairs.pair20
#print axioms Chambers.Pairs.pair20
#check @Chambers.Tie.unequal
#print axioms Chambers.Tie.unequal
#check @Chambers.Tie.invariant
#print axioms Chambers.Tie.invariant
#check @Chambers.Pairs.Three.bound
#print axioms Chambers.Pairs.Three.bound
#check @Chambers.minus_twenty_eight
#print axioms Chambers.minus_twenty_eight
#check @Chambers.lower225
#print axioms Chambers.lower225
#check @Chambers.AlignTrio.two_sources
#print axioms Chambers.AlignTrio.two_sources
#check @Chambers.AlignTrio.two_sinks
#print axioms Chambers.AlignTrio.two_sinks
#check @Chambers.Pairs.six_triples
#print axioms Chambers.Pairs.six_triples
#check @Chambers.minus_thirty_four
#print axioms Chambers.minus_thirty_four
#check @Chambers.lower249
#print axioms Chambers.lower249
#check @Chambers.Fraction.Shape.separation
#print axioms Chambers.Fraction.Shape.separation
#check @Chambers.Fraction.Shape.no_loop
#print axioms Chambers.Fraction.Shape.no_loop
#check @Chambers.Opposite.Shape.unique
#print axioms Chambers.Opposite.Shape.unique
#check @Chambers.Opposite.Shape.multiplier
#print axioms Chambers.Opposite.Shape.multiplier
#check @Chambers.Fence.no_circuit
#print axioms Chambers.Fence.no_circuit
#check @Chambers.Fence.Model.loop
#print axioms Chambers.Fence.Model.loop
#check @Chambers.Opposite.Box.outer
#print axioms Chambers.Opposite.Box.outer
#check @Chambers.Hopf.WithOuter.splitting
#print axioms Chambers.Hopf.WithOuter.splitting
#check @Chambers.Opposite.plus_both
#print axioms Chambers.Opposite.plus_both
#check @Chambers.Opposite.minus_both
#print axioms Chambers.Opposite.minus_both
#check @Chambers.Opposite.large_both
#print axioms Chambers.Opposite.large_both
#check @Chambers.Dual.nine_plus
#print axioms Chambers.Dual.nine_plus
#check @Chambers.Dual.eight_minus
#print axioms Chambers.Dual.eight_minus
#check @Chambers.lower261
#print axioms Chambers.lower261
#check @Chambers.exact_iff_upper
#print axioms Chambers.exact_iff_upper
#check @Chambers.Trine.sources
#print axioms Chambers.Trine.sources
#check @Chambers.Trine.sinks
#print axioms Chambers.Trine.sinks
#check @Chambers.Twin.high_sources
#print axioms Chambers.Twin.high_sources
#check @Chambers.Twin.high_sinks
#print axioms Chambers.Twin.high_sinks
#check @Chambers.Tests.Dual.no_circuit
#print axioms Chambers.Tests.Dual.no_circuit
#check @Chambers.Tests.Dual.signed
#print axioms Chambers.Tests.Dual.signed
#check @Chambers.Tests.Dual.top_first
#print axioms Chambers.Tests.Dual.top_first
#check @Chambers.Tests.Dual.bottom_first
#print axioms Chambers.Tests.Dual.bottom_first
#check @Chambers.Wheel.Guard.obstruction
#print axioms Chambers.Wheel.Guard.obstruction
#check @Chambers.Wheel.Guard.produces
#print axioms Chambers.Wheel.Guard.produces
#check @Chambers.Bautin.seven
#print axioms Chambers.Bautin.seven
#check @Chambers.Bautin.free
#print axioms Chambers.Bautin.free
#check @Chambers.Bautin.blank
#print axioms Chambers.Bautin.blank
#check @Chambers.Hopf.SimpleMark.one_germ
#print axioms Chambers.Hopf.SimpleMark.one_germ
#check @Chambers.Hopf.SimpleMark.two_germ
#print axioms Chambers.Hopf.SimpleMark.two_germ
#check @Chambers.Hopf.SimpleMark.three_germ
#print axioms Chambers.Hopf.SimpleMark.three_germ
#check @Chambers.exactly_thirty_nine_vacant
#print axioms Chambers.exactly_thirty_nine_vacant
#check @Chambers.Affine.countEmpty_exact
#print axioms Chambers.Affine.countEmpty_exact
#check @Chambers.exact_iff_occupied_centered
#print axioms Chambers.exact_iff_occupied_centered
#check @Chambers.exact_iff_occupied
#print axioms Chambers.exact_iff_occupied
#check @FourCycles.DoubleParams.Band.inner_expands
#print axioms FourCycles.DoubleParams.Band.inner_expands
#check @FourCycles.DoubleParams.Band.outer_contracts
#print axioms FourCycles.DoubleParams.Band.outer_contracts
#check @Chambers.Bautin.Positive.clean
#print axioms Chambers.Bautin.Positive.clean
#check @Chambers.Bautin.at_most_eight
#print axioms Chambers.Bautin.at_most_eight
#check @Chambers.Binest.count_one
#print axioms Chambers.Binest.count_one
#check @Chambers.Binest.count_three
#print axioms Chambers.Binest.count_three
#check @Chambers.Binest.exact_six
#print axioms Chambers.Binest.exact_six
#check @Chambers.Tests.rect_clean
#print axioms Chambers.Tests.rect_clean
#check @Chambers.Tests.rect_narrow
#print axioms Chambers.Tests.rect_narrow
#check @Chambers.Tests.robust_strong
#print axioms Chambers.Tests.robust_strong
#check @Chambers.Node.Elliptic.access
#print axioms Chambers.Node.Elliptic.access
#check @Chambers.SecWeak.alternative
#print axioms Chambers.SecWeak.alternative
#check @ChamberInputs.strong_fold
#print axioms ChamberInputs.strong_fold
#check @ChamberInputs.Other.companion
#print axioms ChamberInputs.Other.companion
#check @ChamberInputs.twist_disappears
#print axioms ChamberInputs.twist_disappears
#check @Chambers.Fence.no_last
#print axioms Chambers.Fence.no_last
#check @Chambers.Fence.Ends.forced
#print axioms Chambers.Fence.Ends.forced
#check @Chambers.Fence.Ends.stays_absent
#print axioms Chambers.Fence.Ends.stays_absent
#check @Chambers.Fence.Fact.recover
#print axioms Chambers.Fence.Fact.recover
#check @Chambers.Fence.Fact.Shape.Region.join
#print axioms Chambers.Fence.Fact.Shape.Region.join
#check @Chambers.SecWeak.row_one
#print axioms Chambers.SecWeak.row_one
#check @Chambers.Ascend.no_triple
#print axioms Chambers.Ascend.no_triple
#check @Chambers.Ascend.plus_large
#print axioms Chambers.Ascend.plus_large
#check @Chambers.Ascend.plus_small
#print axioms Chambers.Ascend.plus_small
#check @Chambers.Dual.Tied.eighteen
#print axioms Chambers.Dual.Tied.eighteen
#check @Chambers.Fence.Fact.standardize
#print axioms Chambers.Fence.Fact.standardize
#check @Chambers.Fence.Fact.Shape.Strip.join
#print axioms Chambers.Fence.Fact.Shape.Strip.join
#check @Chambers.SecWeak.row_two_exact
#print axioms Chambers.SecWeak.row_two_exact
#check @Chambers.Bautin.eight_attached
#print axioms Chambers.Bautin.eight_attached
#check @Chambers.Bautin.eight_cleared
#print axioms Chambers.Bautin.eight_cleared
#check @Chambers.Fence.Pop.enter
#print axioms Chambers.Fence.Pop.enter
#check @Chambers.Fence.row_only
#print axioms Chambers.Fence.row_only
#check @Chambers.Fence.Parity.covered
#print axioms Chambers.Fence.Parity.covered
#check @Chambers.Fence.Parity.two_one
#print axioms Chambers.Fence.Parity.two_one
#check @Chambers.Ascend.four_frame
#print axioms Chambers.Ascend.four_frame
#check @Chambers.Ascend.Well.excludes
#print axioms Chambers.Ascend.Well.excludes
#check @ChamberInputs.positive_contact
#print axioms ChamberInputs.positive_contact
#check @Chambers.Fence.Fact.Shape.Stack.join
#print axioms Chambers.Fence.Fact.Shape.Stack.join
#check @Chambers.Fence.Fact.Shape.Shelter.fair
#print axioms Chambers.Fence.Fact.Shape.Shelter.fair
#check @Chambers.Fence.Port.row
#print axioms Chambers.Fence.Port.row
#check @Chambers.Fence.Port.realizes
#print axioms Chambers.Fence.Port.realizes
#check @Chambers.Fence.Vault.row_only
#print axioms Chambers.Fence.Vault.row_only
#check @ChamberInputs.Flank.unique
#print axioms ChamberInputs.Flank.unique
#check @Chambers.Flank.display
#print axioms Chambers.Flank.display
#check @Chambers.Flank.Well.Fork.bound
#print axioms Chambers.Flank.Well.Fork.bound
#check @Chambers.Sct.Base.frontHigh.final_case
#print axioms Chambers.Sct.Base.frontHigh.final_case
#check @Chambers.Ascend.four_reaches
#print axioms Chambers.Ascend.four_reaches
#check @Chambers.Ascend.minus_large
#print axioms Chambers.Ascend.minus_large
#check @Chambers.Ascend.minus_small
#print axioms Chambers.Ascend.minus_small
#check @Chambers.Dual.exact_nine
#print axioms Chambers.Dual.exact_nine
#check @Chambers.two_nests_plus
#print axioms Chambers.two_nests_plus
#check @Chambers.exact_iff_three_centered
#print axioms Chambers.exact_iff_three_centered
#check @Chambers.exact_iff_three
#print axioms Chambers.exact_iff_three
#check @Chambers.two_nests_minus_sufficient
#print axioms Chambers.two_nests_minus_sufficient
#check @Chambers.Flank.display_ne
#print axioms Chambers.Flank.display_ne
#check @Chambers.Twin.Pair.RailData.projection
#print axioms Chambers.Twin.Pair.RailData.projection
#check @Chambers.Twin.Pair.Hub.ahead
#print axioms Chambers.Twin.Pair.Hub.ahead
#check @Chambers.Twin.Pair.Responsive.strict
#print axioms Chambers.Twin.Pair.Responsive.strict
#check @Chambers.Flank.Well.Full.reaches
#print axioms Chambers.Flank.Well.Full.reaches
#check @Chambers.Flank.Well.Prime.same
#print axioms Chambers.Flank.Well.Prime.same
#check @Chambers.Flank.row_two_exact
#print axioms Chambers.Flank.row_two_exact
#check @Chambers.Fence.Crowd.Three.count
#print axioms Chambers.Fence.Crowd.Three.count
#check @Chambers.Fence.Crowd.row_types
#print axioms Chambers.Fence.Crowd.row_types
#check @Chambers.Fence.Crowd.Endpoint.available
#print axioms Chambers.Fence.Crowd.Endpoint.available
#check @Chambers.Ascend.Shelf.reaches
#print axioms Chambers.Ascend.Shelf.reaches
#check @Chambers.Ascend.Shelf.GoodPair.above
#print axioms Chambers.Ascend.Shelf.GoodPair.above
#check @Chambers.Bautin.Sky.Press.stop
#print axioms Chambers.Bautin.Sky.Press.stop
#check @Chambers.Sct.Base.Loose.absorb
#print axioms Chambers.Sct.Base.Loose.absorb
#check @Chambers.Sct.singles_limit
#print axioms Chambers.Sct.singles_limit
#check @Chambers.Sct.Jump.Reaches.singles
#print axioms Chambers.Sct.Jump.Reaches.singles
#check @Chambers.Twin.Pair.Rider.pure
#print axioms Chambers.Twin.Pair.Rider.pure
#check @Chambers.Twin.Branch.simplex
#print axioms Chambers.Twin.Branch.simplex
#check @Chambers.Twin.Branch.Mixed.aligned_joins
#print axioms Chambers.Twin.Branch.Mixed.aligned_joins
#check @Chambers.Sct.Jump.Frame.grows
#print axioms Chambers.Sct.Jump.Frame.grows
#check @Chambers.Twin.Branch.Mixed.reaches
#print axioms Chambers.Twin.Branch.Mixed.reaches
#check @Chambers.Twin.Branch.Mixed.stream
#print axioms Chambers.Twin.Branch.Mixed.stream
#check @Chambers.Twin.Branch.Mixed.Gear.Live.reaches
#print axioms Chambers.Twin.Branch.Mixed.Gear.Live.reaches
#check @Chambers.Duplex.surplus
#print axioms Chambers.Duplex.surplus
#check @Chambers.Flank.Hub.connected
#print axioms Chambers.Flank.Hub.connected
#check @Chambers.Ascend.Shelf.larger_attached
#print axioms Chambers.Ascend.Shelf.larger_attached
#check @Chambers.Sct.Jump.Bed.survives
#print axioms Chambers.Sct.Jump.Bed.survives
#check @Chambers.Fence.Crowd.Carry.nonnegative
#print axioms Chambers.Fence.Crowd.Carry.nonnegative
#check @Chambers.Fence.Crowd.Doubled.positive
#print axioms Chambers.Fence.Crowd.Doubled.positive
#check @Chambers.Sct.Rich.excludes
#print axioms Chambers.Sct.Rich.excludes
#check @Chambers.Fence.Crowd.double_same
#print axioms Chambers.Fence.Crowd.double_same
#check @Chambers.Pairs.One.exact_six
#print axioms Chambers.Pairs.One.exact_six
#check @Chambers.Sct.Rich.land
#print axioms Chambers.Sct.Rich.land
#check @Chambers.Sct.Rich.Axis.Point.no_circuit
#print axioms Chambers.Sct.Rich.Axis.Point.no_circuit
#check @Chambers.Twin.Pair.Skeleton.flat
#print axioms Chambers.Twin.Pair.Skeleton.flat
#check @Chambers.Sct.Rich.Box.home
#print axioms Chambers.Sct.Rich.Box.home
#check @Chambers.Twin.Branch.Mixed.exact_one
#print axioms Chambers.Twin.Branch.Mixed.exact_one
#check @Chambers.Fence.Crowd.single_reduced
#print axioms Chambers.Fence.Crowd.single_reduced
#check @Chambers.Ascend.Basin.obstruction
#print axioms Chambers.Ascend.Basin.obstruction
#check @Chambers.Ascend.Basin.Waves.firm
#print axioms Chambers.Ascend.Basin.Waves.firm
#check @Chambers.Ascend.Basin.Area.negative_simple
#print axioms Chambers.Ascend.Basin.Area.negative_simple
#check @Chambers.Sct.Jump.Wire.Panel.exact_event
#print axioms Chambers.Sct.Jump.Wire.Panel.exact_event
#check @Chambers.Sct.Jump.Wire.pair_weak
#print axioms Chambers.Sct.Jump.Wire.pair_weak
#check @Chambers.Fence.Crowd.mixed_single
#print axioms Chambers.Fence.Crowd.mixed_single
#check @Chambers.OneOrbit.Plus.of_survivors
#print axioms Chambers.OneOrbit.Plus.of_survivors
#check @Chambers.Twin.Branch.Survivor.prime
#print axioms Chambers.Twin.Branch.Survivor.prime
#check @Chambers.Sct.Hold.Apex.safe
#print axioms Chambers.Sct.Hold.Apex.safe
#check @Chambers.Sct.Hold.Apex.traced
#print axioms Chambers.Sct.Hold.Apex.traced
#check @Chambers.Ascend.Basin.Peak.restricted_zero
#print axioms Chambers.Ascend.Basin.Peak.restricted_zero
#check @Chambers.Ascend.Basin.Area.slow
#print axioms Chambers.Ascend.Basin.Area.slow
#check @Chambers.Ascend.Basin.Shear.clear
#print axioms Chambers.Ascend.Basin.Shear.clear
#check @Chambers.Sct.Jump.Wire.Panel.emits
#print axioms Chambers.Sct.Jump.Wire.Panel.emits
#check @Chambers.Sct.Jump.Wire.Panel.receives
#print axioms Chambers.Sct.Jump.Wire.Panel.receives
#check @Chambers.Wheel.Rotor.clock_center
#print axioms Chambers.Wheel.Rotor.clock_center
#check @Chambers.Sct.Hold.Air.capture
#print axioms Chambers.Sct.Hold.Air.capture
#check @Chambers.Sct.Hold.start
#print axioms Chambers.Sct.Hold.start
#check @Chambers.Sct.Hold.cone_reach
#print axioms Chambers.Sct.Hold.cone_reach
#check @Chambers.Sct.Hold.reach
#print axioms Chambers.Sct.Hold.reach
#check @Chambers.Ascend.Basin.indefinite_weak
#print axioms Chambers.Ascend.Basin.indefinite_weak
#check @Chambers.Sct.Jump.Fade.pair_quint
#print axioms Chambers.Sct.Jump.Fade.pair_quint
#check @Chambers.Sct.Jump.Fade.Label.unique
#print axioms Chambers.Sct.Jump.Fade.Label.unique
#check @Chambers.Sct.doubles_count
#print axioms Chambers.Sct.doubles_count
#check @Chambers.Sct.doubles_compare
#print axioms Chambers.Sct.doubles_compare
#check @Chambers.Sct.Hold.land
#print axioms Chambers.Sct.Hold.land
#check @Chambers.Sct.Hold.Stop.either
#print axioms Chambers.Sct.Hold.Stop.either
#check @Chambers.Sct.Hold.tract_apex
#print axioms Chambers.Sct.Hold.tract_apex
#check @Chambers.Ascend.Duets.three_dual_upper
#print axioms Chambers.Ascend.Duets.three_dual_upper
#check @Chambers.Skies.Pop.reached
#print axioms Chambers.Skies.Pop.reached
#check @Chambers.Sct.singles_count
#print axioms Chambers.Sct.singles_count
#check @Chambers.Skies.East.mixed
#print axioms Chambers.Skies.East.mixed
#check @Chambers.two_nests_exact
#print axioms Chambers.two_nests_exact
#check @Chambers.exact_iff_two
#print axioms Chambers.exact_iff_two
#check @Chambers.Dual.exact_eight
#print axioms Chambers.Dual.exact_eight
#check @Chambers.Sct.Hold.Stop.level
#print axioms Chambers.Sct.Hold.Stop.level
#check @Chambers.Sct.Hold.one_of_doubles
#print axioms Chambers.Sct.Hold.one_of_doubles
#check @Chambers.Sct.Hold.Wall.Params.Track.sweep
#print axioms Chambers.Sct.Hold.Wall.Params.Track.sweep
#check @Chambers.Sct.Hold.Wall.Params.Track.energy_rate
#print axioms Chambers.Sct.Hold.Wall.Params.Track.energy_rate
#check @Chambers.Skies.one_connected
#print axioms Chambers.Skies.one_connected
#check @Chambers.Sct.Jump.Shoal.pair_quint
#print axioms Chambers.Sct.Jump.Shoal.pair_quint
#check @Chambers.Sct.Jump.Shoal.Cove.small
#print axioms Chambers.Sct.Jump.Shoal.Cove.small
#print Chambers.twoNestComponents
#check @Chambers.Sct.Hold.Wall.Params.Track.arrives
#print axioms Chambers.Sct.Hold.Wall.Params.Track.arrives
#check @Chambers.Sct.Hold.finish
#print axioms Chambers.Sct.Hold.finish
#check @Chambers.OneOrbit.Plus.exact_seven
#print axioms Chambers.OneOrbit.Plus.exact_seven
#check @Chambers.one_nest_plus
#print axioms Chambers.one_nest_plus
#check @Chambers.reduced_count
#print axioms Chambers.reduced_count
#check @Chambers.exact_iff_one
#print axioms Chambers.exact_iff_one
#check @Chambers.last_sum
#print axioms Chambers.last_sum
#check @Chambers.exact_iff_last_rows
#print axioms Chambers.exact_iff_last_rows
#check @Chambers.Sct.Jump.Shoal.Cove.pairs_join
#print axioms Chambers.Sct.Jump.Shoal.Cove.pairs_join
#check @Chambers.gap261
#print axioms Chambers.gap261
#check @Chambers.Last.types
#print axioms Chambers.Last.types
#check @Chambers.Last.single
#print axioms Chambers.Last.single
#check @Chambers.Last.double
#print axioms Chambers.Last.double
#check @Chambers.Trident.other_pos
#print axioms Chambers.Trident.other_pos
#check @Chambers.Trident.deadline
#print axioms Chambers.Trident.deadline
#check @Chambers.Trident.Sound.edgeCase
#print axioms Chambers.Trident.Sound.edgeCase
#check @Chambers.Ascend.Basin.Vale.negative_tight
#print axioms Chambers.Ascend.Basin.Vale.negative_tight
#check @Chambers.Ascend.Basin.Vale.index_tight
#print axioms Chambers.Ascend.Basin.Vale.index_tight
#check @Chambers.Ascend.Basin.Vale.all_supported
#print axioms Chambers.Ascend.Basin.Vale.all_supported
#check @Chambers.Ascend.Basin.Vale.lands
#print axioms Chambers.Ascend.Basin.Vale.lands
#check @Chambers.Sct.Jump.Shoal.back_bound
#print axioms Chambers.Sct.Jump.Shoal.back_bound
#check @Chambers.Sct.Inlet.Sheet.Carries.split_join
#print axioms Chambers.Sct.Inlet.Sheet.Carries.split_join
#check @Chambers.Skies.Median.Double.counted
#print axioms Chambers.Skies.Median.Double.counted
#check @TridentBranch.excludes
#print axioms TridentBranch.excludes
#check @Chambers.Lag.barrier
#print axioms Chambers.Lag.barrier
#check @Chambers.Crest.cone
#print axioms Chambers.Crest.cone
#check @Chambers.Crest.tube
#print axioms Chambers.Crest.tube
#check @Chambers.Crest.Turns.radial
#print axioms Chambers.Crest.Turns.radial
#check @Chambers.Crest.away
#print axioms Chambers.Crest.away
#check @Chambers.Crest.gap
#print axioms Chambers.Crest.gap
#check @Chambers.Ascend.Basin.Vale.Selected.challenge
#print axioms Chambers.Ascend.Basin.Vale.Selected.challenge
#check @Chambers.Ascend.Basin.Vale.Gate.quintic
#print axioms Chambers.Ascend.Basin.Vale.Gate.quintic
#check @Chambers.Ascend.Basin.Vale.Gate.escape
#print axioms Chambers.Ascend.Basin.Vale.Gate.escape
#check @Chambers.Sct.Inlet.Sheet.Bay.join
#print axioms Chambers.Sct.Inlet.Sheet.Bay.join
#check @Chambers.Skies.Median.Double.linked
#print axioms Chambers.Skies.Median.Double.linked
#check @Chambers.Crest.roof
#print axioms Chambers.Crest.roof
#check @Chambers.Crest.safe
#print axioms Chambers.Crest.safe
#check @Chambers.Crest.Bend.beyond
#print axioms Chambers.Crest.Bend.beyond
#check @Chambers.Crest.Transfer.Formula.works
#print axioms Chambers.Crest.Transfer.Formula.works
#check @Chambers.Crest.Transfer.Raw.moves
#print axioms Chambers.Crest.Transfer.Raw.moves
#check @Chambers.Crest.Below.twin
#print axioms Chambers.Crest.Below.twin
#check @Chambers.Crest.Transfer.wind_raw
#print axioms Chambers.Crest.Transfer.wind_raw
#check @Chambers.Ascend.Basin.Vale.pressure_scalar
#print axioms Chambers.Ascend.Basin.Vale.pressure_scalar
#check @Chambers.Ascend.Basin.Vale.upper_peak
#print axioms Chambers.Ascend.Basin.Vale.upper_peak
#check @Chambers.Ascend.Basin.Vale.upper_first
#print axioms Chambers.Ascend.Basin.Vale.upper_first
#check @Chambers.Ascend.Basin.Vale.upper_second
#print axioms Chambers.Ascend.Basin.Vale.upper_second
#check @Chambers.Ascend.Basin.Vale.three_connected
#print axioms Chambers.Ascend.Basin.Vale.three_connected
#check @Chambers.three_nested
#print axioms Chambers.three_nested
#check @Chambers.exact_iff_pairs
#print axioms Chambers.exact_iff_pairs
#check @Chambers.two_rows
#print axioms Chambers.two_rows
#check @Chambers.Sct.Inlet.doubles_count
#print axioms Chambers.Sct.Inlet.doubles_count
#check @Chambers.Last.seven_bounds
#print axioms Chambers.Last.seven_bounds
#check @Chambers.Skies.Median.singles_bound
#print axioms Chambers.Skies.Median.singles_bound
#check @Chambers.Skies.Median.doubles_bound
#print axioms Chambers.Skies.Median.doubles_bound
#check @Chambers.Ascend.Dune.Sheet.paired
#print axioms Chambers.Ascend.Dune.Sheet.paired
#check @Chambers.Ascend.Dune.Sheet.single
#print axioms Chambers.Ascend.Dune.Sheet.single
#check @Chambers.Ascend.Dune.reachable
#print axioms Chambers.Ascend.Dune.reachable
#check @Chambers.Ascend.Dune.signed_short
#print axioms Chambers.Ascend.Dune.signed_short
#check @Chambers.Ascend.Dune.Gulf.weak
#print axioms Chambers.Ascend.Dune.Gulf.weak
#check @Chambers.Sct.Inlet.Sheet.Valid.dusk
#print axioms Chambers.Sct.Inlet.Sheet.Valid.dusk
#check @Chambers.Skies.Median.positive_source
#print axioms Chambers.Skies.Median.positive_source
#check @Chambers.Skies.Median.positive_sink
#print axioms Chambers.Skies.Median.positive_sink
#check @Chambers.Corners.Room.surround
#print axioms Chambers.Corners.Room.surround
#check @Chambers.Corners.enter
#print axioms Chambers.Corners.enter
#check @Chambers.Jetty.opening
#print axioms Chambers.Jetty.opening
#check @Chambers.Ascend.Basin.Curl.prepared
#print axioms Chambers.Ascend.Basin.Curl.prepared
#check @Chambers.Jetty.Cargo.tight
#print axioms Chambers.Jetty.Cargo.tight
#check @Chambers.Jetty.minimum_alternative
#print axioms Chambers.Jetty.minimum_alternative
#check @Chambers.Sct.Inlet.Sheet.Valid.same_sink
#print axioms Chambers.Sct.Inlet.Sheet.Valid.same_sink
#check @Chambers.Skies.Median.Coast.sink_avoids
#print axioms Chambers.Skies.Median.Coast.sink_avoids
#check @Chambers.Skies.Median.Coast.source_avoids
#print axioms Chambers.Skies.Median.Coast.source_avoids
#check @Chambers.Ascend.Dune.Sail.ordered
#print axioms Chambers.Ascend.Dune.Sail.ordered
#check @Chambers.Jetty.bridge
#print axioms Chambers.Jetty.bridge
#check @Chambers.Ascend.Basin.Curl.regular
#print axioms Chambers.Ascend.Basin.Curl.regular
#check @Chambers.Jetty.detects
#print axioms Chambers.Jetty.detects
#check @Chambers.Jetty.Arrival.choices
#print axioms Chambers.Jetty.Arrival.choices
#check @Chambers.Jetty.Arrival.crossing
#print axioms Chambers.Jetty.Arrival.crossing
#check @Chambers.Jetty.minimum_trace
#print axioms Chambers.Jetty.minimum_trace
#check @Chambers.Jetty.least_pair_access
#print axioms Chambers.Jetty.least_pair_access
#check @ChamberNegativeAction.path
#print axioms ChamberNegativeAction.path
#check @ChamberNegativeAction.connection
#print axioms ChamberNegativeAction.connection
#check @Chambers.Skies.Median.Coast.sink_arrival
#print axioms Chambers.Skies.Median.Coast.sink_arrival
#check @Chambers.Skies.Median.Coast.source_arrival
#print axioms Chambers.Skies.Median.Coast.source_arrival
#check @Chambers.Unfold.Weak.countable
#print axioms Chambers.Unfold.Weak.countable
#check @Chambers.Sct.Inlet.Sheet.Valid.split_flue
#print axioms Chambers.Sct.Inlet.Sheet.Valid.split_flue
#check @Chambers.Sct.Inlet.Sheet.Flue.join
#print axioms Chambers.Sct.Inlet.Sheet.Flue.join
#check @Chambers.Ascend.Dune.Stream.bridge
#print axioms Chambers.Ascend.Dune.Stream.bridge
#check @Chambers.Jetty.tilted
#print axioms Chambers.Jetty.tilted
#check @Chambers.Jetty.Dock.inward
#print axioms Chambers.Jetty.Dock.inward
#check @Chambers.Jetty.Dock.unique
#print axioms Chambers.Jetty.Dock.unique
#check @Chambers.Jetty.Dock.rise
#print axioms Chambers.Jetty.Dock.rise
#check @Chambers.Jetty.Dock.unlimited
#print axioms Chambers.Jetty.Dock.unlimited
#check @Chambers.Jetty.Triangle.Basis.upstream
#print axioms Chambers.Jetty.Triangle.Basis.upstream
#check @Chambers.Jetty.Triangle.Ring.nonpos
#print axioms Chambers.Jetty.Triangle.Ring.nonpos
#check @Chambers.Jetty.Triangle.Basis.cape
#print axioms Chambers.Jetty.Triangle.Basis.cape
#check @Chambers.Jetty.Triangle.Basis.silent
#print axioms Chambers.Jetty.Triangle.Basis.silent
#check @Chambers.Jetty.Triangle.loop
#print axioms Chambers.Jetty.Triangle.loop
#check @Chambers.Jetty.Triangle.wide
#print axioms Chambers.Jetty.Triangle.wide
#check @Chambers.Jetty.negative_sink_pair
#print axioms Chambers.Jetty.negative_sink_pair
#check @Chambers.Rock.double_pair
#print axioms Chambers.Rock.double_pair
#check @Chambers.Rock.source_pair
#print axioms Chambers.Rock.source_pair
#check @Chambers.Rock.Reef.Domain.convex
#print axioms Chambers.Rock.Reef.Domain.convex
#check @Chambers.Rock.Reef.Lens.Meets.join
#print axioms Chambers.Rock.Reef.Lens.Meets.join
#check @Chambers.Rock.Reef.Tie.connect
#print axioms Chambers.Rock.Reef.Tie.connect
#check @Chambers.Rock.Reef.remaining
#print axioms Chambers.Rock.Reef.remaining
#check @Chambers.Rock.Reef.Zoom.Fit.meets
#print axioms Chambers.Rock.Reef.Zoom.Fit.meets
#check @Chambers.Sct.Inlet.Sheet.Bow.viaNode
#print axioms Chambers.Sct.Inlet.Sheet.Bow.viaNode
#check @Chambers.Sct.Inlet.Sheet.Bowing.weak
#print axioms Chambers.Sct.Inlet.Sheet.Bowing.weak
#check @Chambers.Sct.Inlet.Basin.squeeze
#print axioms Chambers.Sct.Inlet.Basin.squeeze
#check @Chambers.Ascend.Dune.Course.reaches
#print axioms Chambers.Ascend.Dune.Course.reaches
#check @Chambers.Ascend.Dune.Arch.up
#print axioms Chambers.Ascend.Dune.Arch.up
#check @Chambers.Skies.Median.Coast.Gust.source_heated
#print axioms Chambers.Skies.Median.Coast.Gust.source_heated
#check @Chambers.Skies.Median.Coast.Wave.Tide.sink_ext
#print axioms Chambers.Skies.Median.Coast.Wave.Tide.sink_ext
#check @Chambers.Skies.Median.Coast.Wave.clear_linked
#print axioms Chambers.Skies.Median.Coast.Wave.clear_linked
#check @Chambers.Skies.Median.Coast.Wave.Echo.connected
#print axioms Chambers.Skies.Median.Coast.Wave.Echo.connected
#check @Chambers.Skies.Median.Coast.sink_docked
#print axioms Chambers.Skies.Median.Coast.sink_docked
#check @Chambers.Skies.Median.Coast.source_docked
#print axioms Chambers.Skies.Median.Coast.source_docked
#check @Chambers.Last.six_bounds
#print axioms Chambers.Last.six_bounds
#check @Chambers.Sct.Inlet.singles_count
#print axioms Chambers.Sct.Inlet.singles_count
#check @Chambers.Ascend.Dune.Arch.Knit.peak_hit
#print axioms Chambers.Ascend.Dune.Arch.Knit.peak_hit
#check @Chambers.Skies.Median.Coast.Gust.sink_connected
#print axioms Chambers.Skies.Median.Coast.Gust.sink_connected
#check @Chambers.Rock.Surge.Trip.caught
#print axioms Chambers.Rock.Surge.Trip.caught
#check @Chambers.Rock.Surge.Trip.noWitness
#print axioms Chambers.Rock.Surge.Trip.noWitness
#check @Chambers.Rock.Surge.contact_sign
#print axioms Chambers.Rock.Surge.contact_sign
#check @Chambers.Rock.Surge.Sweep.Rail.ride
#print axioms Chambers.Rock.Surge.Sweep.Rail.ride
#check @Chambers.Ascend.Dune.Arch.ordered_of_hitch
#print axioms Chambers.Ascend.Dune.Arch.ordered_of_hitch
#check @Chambers.Rock.Surge.sink_class
#print axioms Chambers.Rock.Surge.sink_class
#check @Chambers.Rock.Surge.sink_access
#print axioms Chambers.Rock.Surge.sink_access
#check @Chambers.Rock.Surge.Fold.raises
#print axioms Chambers.Rock.Surge.Fold.raises
#check @Chambers.Rock.Spring.forbids
#print axioms Chambers.Rock.Spring.forbids
#check @Chambers.Rock.Spring.Land.hot
#print axioms Chambers.Rock.Spring.Land.hot
#check @Chambers.Rock.Spring.Slope.sign_shift
#print axioms Chambers.Rock.Spring.Slope.sign_shift
#check @Chambers.Rock.Spring.Slope.worth
#print axioms Chambers.Rock.Spring.Slope.worth
#check @Chambers.Rock.Spring.visits
#print axioms Chambers.Rock.Spring.visits
#check @Chambers.Rock.Spring.upper
#print axioms Chambers.Rock.Spring.upper
#check @Chambers.Rock.Marina.enter
#print axioms Chambers.Rock.Marina.enter
#check @Chambers.Rock.Beacon.diminish
#print axioms Chambers.Rock.Beacon.diminish
#check @Chambers.Rock.Beacon.exactWind
#print axioms Chambers.Rock.Beacon.exactWind
#check @Chambers.Skies.Median.Coast.reached
#print axioms Chambers.Skies.Median.Coast.reached
#check @Chambers.Ascend.Dune.Arch.Arc.Pitch.direction_active
#print axioms Chambers.Ascend.Dune.Arch.Arc.Pitch.direction_active
#check @Chambers.Hinge.enter
#print axioms Chambers.Hinge.enter
#check @Chambers.Hinge.beginHot
#print axioms Chambers.Hinge.beginHot
#check @Chambers.Hinge.orbit_saddle
#print axioms Chambers.Hinge.orbit_saddle
#check @Chambers.Hinge.Safe.ceiling
#print axioms Chambers.Hinge.Safe.ceiling
#check @Chambers.Hinge.Safe.reg
#print axioms Chambers.Hinge.Safe.reg
#check @Chambers.Hinge.rejects
#print axioms Chambers.Hinge.rejects
#check @Chambers.Hinge.sharp_live
#print axioms Chambers.Hinge.sharp_live
#check @Chambers.Hinge.bypass
#print axioms Chambers.Hinge.bypass
#check @Chambers.Hinge.Passage
#print axioms Chambers.Hinge.Passage
#check @Chambers.Hinge.works
#print axioms Chambers.Hinge.works
#check @Chambers.Hinge.terminal
#print axioms Chambers.Hinge.terminal
#check @Chambers.Hinge.Fleet.reaches
#print axioms Chambers.Hinge.Fleet.reaches
#check @Chambers.Hinge.Route.start
#print axioms Chambers.Hinge.Route.start
#check @Chambers.Hinge.Route.interval
#print axioms Chambers.Hinge.Route.interval
#check @Chambers.Quay.from_beach
#print axioms Chambers.Quay.from_beach
#check @Chambers.Skies.Median.negative_sink
#print axioms Chambers.Skies.Median.negative_sink
#check @Chambers.Ascend.Dune.Arch.ordered
#print axioms Chambers.Ascend.Dune.Arch.ordered
#check @Chambers.Hinge.track
#print axioms Chambers.Hinge.track
#check @Chambers.Hinge.Active.same
#print axioms Chambers.Hinge.Active.same
#check @Chambers.Hinge.descent
#print axioms Chambers.Hinge.descent
#check @Chambers.Hinge.weak_suffices
#print axioms Chambers.Hinge.weak_suffices
#check @Chambers.Hinge.Ore.land
#print axioms Chambers.Hinge.Ore.land
#check @Chambers.Hinge.Ore.solves
#print axioms Chambers.Hinge.Ore.solves
#check @Chambers.Hinge.Ore.projection
#print axioms Chambers.Hinge.Ore.projection
#check @Chambers.Hinge.Ore.Samples.gives
#print axioms Chambers.Hinge.Ore.Samples.gives
#check @Chambers.Hinge.Ore.dim
#print axioms Chambers.Hinge.Ore.dim
#check @Chambers.Hinge.Ore.Glow
#print axioms Chambers.Hinge.Ore.Glow
#check @Chambers.Hinge.Ore.close
#print axioms Chambers.Hinge.Ore.close
#check @Chambers.Hinge.Ore.Gust.strict
#print axioms Chambers.Hinge.Ore.Gust.strict
#check @Chambers.Portico.Data.Colour.blank
#print axioms Chambers.Portico.Data.Colour.blank
#check @Chambers.Skies.Median.Haven.Ash.wall
#print axioms Chambers.Skies.Median.Haven.Ash.wall
#check @Chambers.Skies.Median.Haven.Yew.circuit_pressure
#print axioms Chambers.Skies.Median.Haven.Yew.circuit_pressure
#check @Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.reached
#print axioms Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.reached
#check @Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.Splash.Up.tracks
#print axioms Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.Splash.Up.tracks
#check @Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.Splash.Travel.clean
#print axioms Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.Splash.Travel.clean
#check @Chambers.Hinge.Ore.bad_limit
#print axioms Chambers.Hinge.Ore.bad_limit
#check @Chambers.Hinge.Ore.reserve
#print axioms Chambers.Hinge.Ore.reserve
#check @Chambers.Hinge.Ore.bad_low
#print axioms Chambers.Hinge.Ore.bad_low
#check @Chambers.Hinge.Ore.stamp
#print axioms Chambers.Hinge.Ore.stamp
#check @Chambers.Hinge.Pier.crossed
#print axioms Chambers.Hinge.Pier.crossed
#check @Chambers.Hinge.Pier.hot_tip
#print axioms Chambers.Hinge.Pier.hot_tip
#check @Chambers.Hinge.Pier.View.grade
#print axioms Chambers.Hinge.Pier.View.grade
#check @Chambers.Hinge.Pier.Go.bottom
#print axioms Chambers.Hinge.Pier.Go.bottom
#check @Chambers.Hinge.Pier.Go.opens
#print axioms Chambers.Hinge.Pier.Go.opens
#check @Chambers.Hinge.Pier.impossible
#print axioms Chambers.Hinge.Pier.impossible
#check @Chambers.Hinge.Pier.opposite
#print axioms Chambers.Hinge.Pier.opposite
#check @Chambers.Hinge.Pier.uniform
#print axioms Chambers.Hinge.Pier.uniform
#check @Chambers.Hinge.Pier.weak_all
#print axioms Chambers.Hinge.Pier.weak_all
#check @Chambers.Hinge.Pier.upper
#print axioms Chambers.Hinge.Pier.upper
#check @Chambers.Last.five_bounds
#print axioms Chambers.Last.five_bounds
#check @Chambers.Portico.Data.Visit.all
#print axioms Chambers.Portico.Data.Visit.all
#check @Chambers.Portico.Current.obstacle
#print axioms Chambers.Portico.Current.obstacle
#check @Chambers.Skies.Median.Haven.Rowan.weak
#print axioms Chambers.Skies.Median.Haven.Rowan.weak
#check @Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.ordered
#print axioms Chambers.Ascend.Dune.Arch.Arc.Loom.Boom.ordered
#check @Chambers.Skies.Median.doubles
#print axioms Chambers.Skies.Median.doubles
#check @Chambers.Last.four_bounds
#print axioms Chambers.Last.four_bounds
#check @Chambers.Ascend.Dune.Zephyr.Shear.calm
#print axioms Chambers.Ascend.Dune.Zephyr.Shear.calm
#check @Chambers.Ascend.Dune.Zephyr.Shear.derivative
#print axioms Chambers.Ascend.Dune.Zephyr.Shear.derivative
#check @Chambers.Ascend.Dune.Zephyr.vacant
#print axioms Chambers.Ascend.Dune.Zephyr.vacant
#check @Chambers.Ascend.Dune.Zephyr.Move.lowFold
#print axioms Chambers.Ascend.Dune.Zephyr.Move.lowFold
#check @Chambers.Ascend.Dune.Zephyr.reduction
#print axioms Chambers.Ascend.Dune.Zephyr.reduction
#check @Chambers.Ascend.Dune.Zephyr.Air.rear_free
#print axioms Chambers.Ascend.Dune.Zephyr.Air.rear_free
#check @Chambers.Ascend.Dune.Zephyr.Lane.home
#print axioms Chambers.Ascend.Dune.Zephyr.Lane.home
#check @Chambers.Ascend.Dune.Zephyr.Lake.Pair.positive
#print axioms Chambers.Ascend.Dune.Zephyr.Lake.Pair.positive
#check @Chambers.Ascend.Dune.Zephyr.Lake.Pair.good
#print axioms Chambers.Ascend.Dune.Zephyr.Lake.Pair.good
#check @Chambers.Ascend.Dune.Zephyr.Lake.interval
#print axioms Chambers.Ascend.Dune.Zephyr.Lake.interval
#check @Chambers.Ascend.Dune.Zephyr.Lake.path
#print axioms Chambers.Ascend.Dune.Zephyr.Lake.path
#check @Chambers.Ascend.Dune.Zephyr.Lake.home
#print axioms Chambers.Ascend.Dune.Zephyr.Lake.home
#check @Chambers.Ascend.Dune.Zephyr.Glen.limit_size
#print axioms Chambers.Ascend.Dune.Zephyr.Glen.limit_size
#check @Chambers.Ascend.Dune.Zephyr.Glen.stays_green
#print axioms Chambers.Ascend.Dune.Zephyr.Glen.stays_green
#check @Chambers.Ascend.Dune.Zephyr.Glen.lift
#print axioms Chambers.Ascend.Dune.Zephyr.Glen.lift
#check @Chambers.Ascend.Dune.Zephyr.Glen.landing
#print axioms Chambers.Ascend.Dune.Zephyr.Glen.landing
#check @Chambers.Ascend.Dune.Zephyr.Glen.home
#print axioms Chambers.Ascend.Dune.Zephyr.Glen.home
#check @Chambers.Ascend.Dune.Braid.region
#print axioms Chambers.Ascend.Dune.Braid.region
#check @Chambers.Ascend.Dune.Braid.tight
#print axioms Chambers.Ascend.Dune.Braid.tight
#check @Chambers.Ascend.Dune.Braid.incident
#print axioms Chambers.Ascend.Dune.Braid.incident
#check @Chambers.Ascend.Dune.Stream.Rill.ordered
#print axioms Chambers.Ascend.Dune.Stream.Rill.ordered
#check @Chambers.Portico.Data.Ember.move
#print axioms Chambers.Portico.Data.Ember.move
#check @Chambers.Skies.Median.Haven.Holly.Touch.unique
#print axioms Chambers.Skies.Median.Haven.Holly.Touch.unique
#check @Chambers.Ascend.Dune.Zephyr.Brook.High.carry
#print axioms Chambers.Ascend.Dune.Zephyr.Brook.High.carry
#check @Chambers.Ascend.Dune.Zephyr.Brook.deep
#print axioms Chambers.Ascend.Dune.Zephyr.Brook.deep
#check @Chambers.Ascend.Dune.Zephyr.Brook.response_pos
#print axioms Chambers.Ascend.Dune.Zephyr.Brook.response_pos
#check @Chambers.Ascend.Dune.Zephyr.Bluff.ride
#print axioms Chambers.Ascend.Dune.Zephyr.Bluff.ride
#check @Chambers.Ascend.Dune.Zephyr.Bluff.regular
#print axioms Chambers.Ascend.Dune.Zephyr.Bluff.regular
#check @Chambers.Ascend.Dune.Zephyr.Cove.increase
#print axioms Chambers.Ascend.Dune.Zephyr.Cove.increase
#check @Chambers.Ascend.Dune.Zephyr.Cove.peak_advance
#print axioms Chambers.Ascend.Dune.Zephyr.Cove.peak_advance
#check @Chambers.Ascend.Dune.Zephyr.Cove.weak
#print axioms Chambers.Ascend.Dune.Zephyr.Cove.weak
#check @Chambers.Ascend.Dune.Mesa.upright
#print axioms Chambers.Ascend.Dune.Mesa.upright
#check @Chambers.Ascend.Dune.Mesa.downward
#print axioms Chambers.Ascend.Dune.Mesa.downward
#check @Chambers.Ascend.Dune.Plateau.ordered
#print axioms Chambers.Ascend.Dune.Plateau.ordered
#check @Chambers.Skies.Median.Haven.Willow.strong
#print axioms Chambers.Skies.Median.Haven.Willow.strong
#check @Chambers.Skies.Median.Haven.Hazel.reduce
#print axioms Chambers.Skies.Median.Haven.Hazel.reduce
#check @Chambers.Portico.Hill.Horn
#print axioms Chambers.Portico.Hill.Horn
#check @Chambers.Portico.Hill.limit
#print axioms Chambers.Portico.Hill.limit
#check @Chambers.Portico.Hill.Crest.quill
#print axioms Chambers.Portico.Hill.Crest.quill
#check @Chambers.Skies.Median.singles
#print axioms Chambers.Skies.Median.singles
#check @Chambers.Portico.Hill.resolve
#print axioms Chambers.Portico.Hill.resolve
#check @Chambers.Portico.upper
#print axioms Chambers.Portico.upper
#check @Chambers.Last.two_bounds
#print axioms Chambers.Last.two_bounds
#check @Chambers.Ascend.Dune.Zephyr.Slope.degree
#print axioms Chambers.Ascend.Dune.Zephyr.Slope.degree
#check @Chambers.Ascend.Dune.Zephyr.Slope.cancel
#print axioms Chambers.Ascend.Dune.Zephyr.Slope.cancel
#check @Chambers.Ascend.Dune.Zephyr.Slope.Port.thrust
#print axioms Chambers.Ascend.Dune.Zephyr.Slope.Port.thrust
#check @Chambers.Ascend.Dune.Zephyr.Slope.size
#print axioms Chambers.Ascend.Dune.Zephyr.Slope.size
#check @Chambers.Ascend.Dune.Zephyr.Slope.incident
#print axioms Chambers.Ascend.Dune.Zephyr.Slope.incident
#check @Chambers.Ascend.Dune.Zephyr.Slope.Ridge.profit
#print axioms Chambers.Ascend.Dune.Zephyr.Slope.Ridge.profit
#check @Chambers.Ascend.Dune.Zephyr.Dike.Grid.bound
#print axioms Chambers.Ascend.Dune.Zephyr.Dike.Grid.bound
#check @Chambers.Ascend.Dune.Zephyr.Dike.Grid.free
#print axioms Chambers.Ascend.Dune.Zephyr.Dike.Grid.free
#check @Chambers.Ascend.Dune.Zephyr.Dike.Grid.improves
#print axioms Chambers.Ascend.Dune.Zephyr.Dike.Grid.improves
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.raises
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.raises
#check @Chambers.Ascend.Dune.Glade.arrived
#print axioms Chambers.Ascend.Dune.Glade.arrived
#check @Chambers.Ascend.Dune.Glade.safe_summit
#print axioms Chambers.Ascend.Dune.Glade.safe_summit
#check @Chambers.Ascend.Dune.Glade.unified
#print axioms Chambers.Ascend.Dune.Glade.unified
#check @Chambers.Ascend.Dune.double
#print axioms Chambers.Ascend.Dune.double
#check @Chambers.Ascend.Dune.Zephyr.Cliff.home
#print axioms Chambers.Ascend.Dune.Zephyr.Cliff.home
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.mixed_falls
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.mixed_falls
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.Ridge.outrun
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.Ridge.outrun
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.Quiet.dips
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.Quiet.dips
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.summit
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.summit
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.weak_home
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.weak_home
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.overtake
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.overtake
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.obstacle
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.obstacle
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.crosses
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.crosses
#check @Chambers.Ascend.Dune.Zephyr.Tidepool.single
#print axioms Chambers.Ascend.Dune.Zephyr.Tidepool.single
