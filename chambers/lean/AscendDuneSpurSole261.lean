import AscendDuneSpurSlow261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

namespace Close
open Motion (Fix)
variable {y L R :ℝ} {D G:ℝ→ℝ} {p:Params}

theorem only (h:Tip p m x) (b:Cross p m y):y=x:=by
  have hu {a c:ℝ} (ha:Cross p m a) (hc:Cross p m c) (hl:a<c)
      (hy:y∈Icc a c) (hx:x∈Icc a c) (he:x≠y):False:=by
    obtain ⟨L,R,hL,hl',hr,hleft,hright,hret⟩:=Ascend.window hc h.hot ha.ray.pos hl.le
    have hu:∀x∈Icc L R,HasRay p.field m x:=fun x hx=>hret x ⟨hL.trans_le hx.1,hx.2⟩
    have hv:=larger_bound h.side h.beta.le h.hot (alpha h.toRed h.side) (enclosed_good ha.surrounds ha.zero) ha.pos hu hleft hright
    exact hv (.inr (.inr (.inr (.inl ⟨x,y,he,⟨⟨⟨⟨hl'.trans_le hx.1,hx.2.trans_lt hr⟩,sub_eq_zero.mpr h.edge.fix⟩,
      h.flat⟩,h.second⟩,⟨⟨hl'.trans_le hy.1,hy.2.trans_lt hr⟩,sub_eq_zero.mpr b.fix⟩⟩))))
  rcases lt_trichotomy y x with hh|hh|hh
  · exact (hu b h.edge hh ⟨le_rfl,hh.le⟩ ⟨hh.le,le_rfl⟩ hh.ne').elim
  · exact hh
  exact (hu h.edge b hh ⟨hh.le,le_rfl⟩ ⟨le_rfl,hh.le⟩ hh.ne).elim

theorem above {D:ℝ→ℝ} (h:ContinuousAt D x) (he:D x=0) (hd:∀ᶠt in 𝓝[<] x,deriv D t<0):
    ∀ᶠt in 𝓝[<] x,0<D t:=by
  have hv:∀ᶠt in 𝓝[<] x,0<deriv (-D) t:=hd.mono fun _ ht=>by simp [ht]
  simpa using below h.neg (by simp [he]) hv
theorem lower₂ (h:AnalyticAt ℝ D x) (he:D x=0) (hd:deriv D x=0) (hv:iteratedDeriv 2 D x<0):
    ∀ᶠt in 𝓝[<] x,D t<0:=by
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hv
  exact below h.continuousAt he (above h.deriv.continuousAt hd
    ((h.deriv.deriv.continuousAt.eventually_mem (Iio_mem_nhds hv)).filter_mono nhdsWithin_le_nhds))
theorem higher₃ (h:AnalyticAt ℝ D x) (he:D x=0) (hd:deriv D x=0)
    (h₂:iteratedDeriv 2 D x=0) (h₃:iteratedDeriv 3 D x<0):
    ∀ᶠt in 𝓝[<] x,0<D t:=by
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at h₂
  rw [show 3=2+1 from rfl,iteratedDeriv_succ'] at h₃
  exact above h.continuousAt he (lower₂ h.deriv hd h₂ h₃)

structure Soft (F:ℝ→ℝ) (L R x:ℝ):Prop where
  mid:x∈Ioo L R
  hit:F x=0
  descent:deriv F x≤0
  l:∀t∈Icc L x,0≤F t
  r:∀t∈Icc x R,F t≤0

theorem crosses {T:ℝ} (h:ContinuousOn D (Icc s t)) (hs:s≤t)
    (hh:D s< T ∧ T<D t ∨ D t<T ∧ T<D s):∃r∈Ioo s t,D r=T:=by
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨r,hr,he⟩:=intermediate_value_Icc hs h ⟨h₁.le,h₂.le⟩
    exact ⟨r,⟨hr.1.lt_of_ne (by intro h;rw [h,he] at h₁;exact h₁.false),
      hr.2.lt_of_ne (by intro h;rw [←h,he] at h₂;exact h₂.false)⟩,he⟩
  obtain ⟨r,hr,he⟩:=intermediate_value_Icc' hs h ⟨h₁.le,h₂.le⟩
  exact ⟨r,⟨hr.1.lt_of_ne (by intro h;rw [h,he] at h₂;exact h₂.false),
    hr.2.lt_of_ne (by intro h;rw [←h,he] at h₁;exact h₁.false)⟩,he⟩

theorem sole (h:ContinuousOn D (Icc L R)) (hh:0<D L) (hg:D R<0)
    (hx:x∈Ioo L R) (he:D x=0) (hd:deriv D x≤0) (hu:∀t∈Ioo L R,D t=0→t=x):Soft D L R x:=by
  refine ⟨hx,he,hd,?_,?_⟩
  · intro r hr
    by_contra! hs
    obtain ⟨z,hz,hE⟩:=crosses (h.mono (Icc_subset_Icc le_rfl (hr.2.trans hx.2.le))) hr.1 (.inr ⟨hs,hh⟩)
    exact (hz.2.trans_le hr.2).ne (hu z ⟨hz.1,hz.2.trans (hr.2.trans_lt hx.2)⟩ hE)
  intro r hr
  by_contra! hs
  obtain ⟨z,hz,hE⟩:=crosses (h.mono (Icc_subset_Icc (hx.1.le.trans hr.1) le_rfl)) hr.2 (.inr ⟨hg,hs⟩)
  exact (hr.1.trans_lt hz.1).ne' (hu z ⟨(hx.1.trans_le hr.1).trans hz.1,hz.2⟩ hE)

end Close

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
