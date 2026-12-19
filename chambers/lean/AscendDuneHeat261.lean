import AscendDuneRails261
import AscendDuneAwning261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Canopy res)
variable {d:Params}
structure Heat (c d : Params) : Prop where
  q : c.q=d.q
  A : c.A=d.A
  gain : ∀{y:ℝ},0<y → c.C*y^2+c.e*y+c.j<d.C*y^2+d.e*y+d.j
namespace Heat

variable (h : Heat c d)
include h
theorem run (m y : ℝ) : Flight.run c m y=Flight.run d m y := by
  simp [Flight.run,Bautin.Sky.dip,Bautin.Sky.off,Bautin.Sky.g,h.A,h.q]
theorem press (m : ℝ) (hy : 0<y) : res c m y<res d m y := by
  unfold res Bautin.Sky.dip Bautin.Sky.off Bautin.Sky.g Params.k
  rw [h.A,h.q]
  linarith only [h.gain hy]
def canopy (w : LargerSide c) (u : Flight d) : Canopy c := by
  have hk:c.k=d.k := by unfold Params.k;rw [h.q]
  have hs := (u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  refine ⟨w,Bautin.Sky.slope u.b,hk.symm ▸ hs,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩
  intro y hy
  have hz : u.ratioTerm y*Flight.run d (u.tangent y) y=res d (u.tangent y) y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [h.run,hz]
  exact h.press _ hy
theorem sharp (w : Well c m) (u : Flight d) : 0<w.canopy (h.canopy w.region u) := by
  apply (w.canopy_at _ 0).mp
  rw [show launch m 0=m by simp [launch]]
  refine ⟨w.upper,?_⟩
  rw [Canopy.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,h.run]
  exact u.run_pos w.upper

end Heat

open Well in
theorem canopy_cycle (h : Well c m) (ht : 0<c.field.trace m) (u : Canopy c)
    (hf : (Limit.fixed (model c)).Finite) (hb : 0<h.canopy u) :
    ∃ x,Cross c m x := by
  have hs := h.spring ht
  have hg := Collar.radius_pos hs.2.1 hs.2.2.ne'
  have hc : Continuous (energy c m) := by
    have he : energy c m=fun x => x^2*energy c m 1 := funext energy_eq
    rw [he];fun_prop
  have ho : energy c m 0<Collar.radius (model c) m := by rw [energy_eq];simpa using hg
  obtain ⟨L,hL,hv⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 (h.canopy u) from Ioo_mem_nhdsGT hb).and
    ((hc.continuousAt.eventually_mem (Iio_mem_nhds ho)).filter_mono nhdsWithin_le_nhds)).exists
  let R := h.canopy u
  have hr (x : ℝ) (hx : x∈Icc L R) := h.canopy_hit ht u hf ⟨hL.1.trans_le hx.1,hx.2⟩
  obtain ⟨z,t,hz,hw,ht',h₀,hy,hR,_⟩ := hr L ⟨le_rfl,hL.2.le⟩
  obtain ⟨d,_,hd,he⟩ := Spring.energy_floor hs hz hw
  have hmin := he t ht'.le
  rw [hd,h₀,hy] at hmin
  change min _ (energy c m L)≤energy c m (rayReturn c.field m L) at hmin
  rw [min_eq_right hv.le,energy_eq L,energy_eq (rayReturn c.field m L)] at hmin
  have hle := (mul_le_mul_iff_left₀ h.energy_one).mp hmin
  have hl : 0≤Confinement.delta c.field m L := sub_nonneg.mpr (by nlinarith only [hle,hL.1,hR.pos'])
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := hr R ⟨hL.2.le,le_rfl⟩
  have hf' (x : ℝ) (hx : x∈Icc L R) : HasRay c.field m x := by
    obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := hr x hx;exact hh
  have hD : ContinuousOn (Confinement.delta c.field m) (Icc L R) := fun x hx =>
    ((((hf' x hx).regular h.zero).1.sub analyticAt_id).continuousAt).continuousWithinAt
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hL.2.le hD ⟨sub_nonpos.mpr he.le,hl⟩
  exact ⟨x,h.zero,h.upper,hf' x hx,sub_eq_zero.mp hz⟩


theorem Glass.heat_up (h : Glass n c m z) (ht : c.θ<0) (hg : Climbs c m)
    (hh : Heat c d) : ¬Nonempty (Flight d) := by
  rintro ⟨v⟩
  let w := h.toSun.well ht h.pure h.up h.zero
  exact no_canopy w h.pure hg (hh.canopy w.region v) (hh.sharp w v)
theorem Backing.heat_back (h : Backing n b c m z) (ht : c.θ<0)
    (hh : Heat c.flipped d.flipped) : ¬Nonempty (Flight d.flipped) := by
  rintro ⟨u⟩
  obtain ⟨a,ha,hz⟩ := h.good.back_well ht
  have hf := ha.region.finite_fixed ((h.toSun.large ht).pure_back h.pure)
  obtain ⟨x,hx⟩ := canopy_cycle ha hz (hh.canopy ha.region u) hf (hh.sharp ha u)
  exact h.toGlass.no_other ⟨_,strong_orbit hx.periodic hx.zero (horiz _) hz.ne' hx.surrounds⟩ hx.pos

end Chambers.Ascend.Dune
