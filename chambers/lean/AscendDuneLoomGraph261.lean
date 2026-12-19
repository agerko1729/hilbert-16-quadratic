import AscendDuneLoomJoint261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

variable {R:ℝ} {F:ℝ→ℝ}
theorem rising (hc:ContinuousAt F x) (he:F x=0) (h:∀ᶠt in 𝓝[>] x,0<deriv F t):∀ᶠt in 𝓝[>] x,0<F t:=by
  obtain ⟨y,hy,hY⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hy] with z hz
  have hd {t:ℝ} (ht:t∈Ioc x z):0<deriv F t:=hY ⟨ht.1,ht.2.trans_lt hz.2⟩
  have hu:StrictMonoOn F (Icc x z):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      rcases ht.1.eq_or_lt with rfl|hr
      · exact hc.continuousWithinAt
      exact (differentiableAt_of_deriv_ne_zero (hd ⟨hr,ht.2⟩).ne').continuousAt.continuousWithinAt
    rw [interior_Icc]
    exact fun _ ht=>hd (Ioo_subset_Ioc_self ht)
  exact he.symm.trans_lt (hu ⟨le_rfl,hz.1.le⟩ ⟨hz.1.le,le_rfl⟩ hz.1)
theorem rising₂ (h:AnalyticAt ℝ F x) (he:F x=0) (hd:deriv F x=0) (hv:0< iteratedDeriv 2 F x):
    ∀ᶠt in 𝓝[>] x,0<F t:=by
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hv
  exact rising h.continuousAt he (rising h.deriv.continuousAt hd
    ((h.deriv.deriv.continuousAt.eventually_mem (Ioi_mem_nhds hv)).filter_mono nhdsWithin_le_nhds))
theorem falling (hc:ContinuousAt F x) (he:F x=0) (h:∀ᶠt in 𝓝[>] x,deriv F t<0):∀ᶠt in 𝓝[>] x,F t<0:=by
  have hv:∀ᶠt in 𝓝[>] x,0<deriv (-F) t:=by
    filter_upwards [h] with t ht
    simp [ht]
  simpa using rising hc.neg (by simp [he]) hv
theorem falling₂ (h:AnalyticAt ℝ F x) (he:F x=0) (hd:deriv F x=0) (hv:iteratedDeriv 2 F x<0):
    ∀ᶠt in 𝓝[>] x,F t<0:=by
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hv
  exact falling h.continuousAt he (falling h.deriv.continuousAt hd
    ((h.deriv.deriv.continuousAt.eventually_mem (Iio_mem_nhds hv)).filter_mono nhdsWithin_le_nhds))
theorem falling₃ (h:AnalyticAt ℝ F x) (he:F x=0) (hd:deriv F x=0)
    (h₂:iteratedDeriv 2 F x=0) (h₃:iteratedDeriv 3 F x<0):
    ∀ᶠt in 𝓝[>] x,F t<0:=by
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at h₂
  rw [show 3=2+1 from rfl,iteratedDeriv_succ'] at h₃
  exact falling h.continuousAt he (falling₂ h.deriv hd h₂ h₃)

theorem nonpos (h:Good p) (ht:Touch 1 false f (codeP p)) (hm:0<p.field.trace m) (he:Cross p m x):deriv (Δ p m) x≤0:=by
  by_contra! hs
  have hv:Δ p m x=0:=sub_eq_zero.mpr he.fix
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos hs hv
  obtain ⟨a,ha,hA⟩:=((show ∀ᶠa in 𝓝[<] x,a∈Ioo 0 x from Ioo_mem_nhdsLT he.ray.pos).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hN:Δ p m a<0:=sign_eq_neg_one_iff.mp (hA.trans (sign_neg (sub_neg.mpr ha.2)))
  obtain ⟨_,b,_,_,hb,_,_,hr⟩:=Ascend.window he hm he.ray.pos le_rfl
  obtain ⟨z,hz,hZ⟩:=((show ∀ᶠz in 𝓝[>] x,z∈Ioo x b from Ioo_mem_nhdsGT hb).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hP:0<Δ p m z:=sign_eq_one_iff.mp (hZ.trans (sign_pos (sub_pos.mpr hz.1)))
  apply no_dip ht h (L:=a) (R:=z) (m:=m)
  refine ⟨he.zero,he.pos,ha.2.trans hz.1,?_,hN,hP⟩
  intro y hy
  exact hr _ ⟨ha.1.trans_le hy.1,hy.2.trans hz.2.le⟩
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
