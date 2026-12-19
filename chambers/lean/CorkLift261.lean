import CorkLeft261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin
open FourCycles FourCycles.Saddle
variable {v:Params}
theorem Load.expel (k:Load v) {P:ℝ→ℝ} (hu:K⊆upperHalfPlane) (hr:ReturnAt v.field K P x):1<deriv P x:=by
  have hp:=v.saddleRange_of_cases (.inl k.mode)
  have hne:v.q≠ -1:=by linarith only [k.mode.2.2.1]
  obtain ⟨_,_,d,he⟩:=flights_of_return hp hu hr
  let s:=d.paired hp
  rw [he,←Real.exp_zero,Real.exp_lt_exp,sub_pos]
  have hc:Excursion.Crossings s.e s.i:=by
    refine ⟨fun t ht => (s.right_slope hp hne ht).differentiableAt,
      fun t ht => (s.left_slope hp hne ht).differentiableAt,?_⟩
    intro x hx hw
    have hu : x ∈ Ioc 0 s.e.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
    have hv : x ∈ Ioc 0 s.i.h := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
    rw [(s.right_slope hp hne hu).deriv, (s.left_slope hp hne hv).deriv]
    obtain ⟨h₁,h₂,h₃⟩:=s.left _ hv
    obtain ⟨h₄,h₅⟩:=s.right _ hu
    have hh:Saddle.F v (s.l x)=Saddle.F v (s.n x):=by
      have hi:=h₃.trans h₅.symm
      rw [height_eq v hne] at hi;linarith only [hi]
    exact (k.right h₄).trans (k.left h₁ h₂ h₄ hh hw)
  apply hc.duration s.common
  intro x hx _ y hy
  have h : y ∈ Ioc 0 s.e.h := ⟨hx.1.trans hy.1,hy.2⟩
  rw [(s.right_slope hp hne h).deriv]
  have hz:limitSlope v<v.γ:=sub_lt_self _ (mul_pos k.hk k.theta)
  exact (((k.right (s.right _ h).1).trans hz).trans (v.gamma_lt_quarter hp.2.2.2)).le
open Confinement Jump in
theorem clearance (h:v.indefinite) (hd:deep v) (hn:Chambers.neutral (Bautin.model v)):mild v ∧ leave v:=by
  have ho:=deep_bound hd
  have ha:=v.A_gt hd.1
  have hk:=v.k_gt ho.1.2.1
  have hh:Jump.Shoal.High v:=⟨h,ho,by linarith only [ho.1.2.1,ha]⟩
  have he:2*(1+v.A)*v.θ<v.β:=by
    linarith only [hd.2,mul_pos (mul_pos (add_pos one_pos h.1) ho.1.2.2.2)
      (show 0<125*v.k-64 by linarith only [hk])]
  suffices hl:mild v by
    refine ⟨hl,?_⟩
    unfold mild at hl;unfold leave
    linarith only [hl,mul_lt_mul_of_pos_left he h.1]
  by_contra hl
  obtain ⟨G,P,r,hr,hs⟩:=(Return.neutral_iff_return _).mp hn
  rw [Ascend.model_field] at hr
  obtain ⟨m,hm,hS,_⟩:=periodic_orbit_mark hr.periodic
  have hu:=upper_orbit hr.periodic hS hm.1 (hh.upper (v:=recode v) hr.periodic hS)
  exact (Load.expel ⟨h,ha.le,he,hl,ho.1.2.1⟩ hu hr).ne' hs
end Basin
end Chambers.Sct.Inlet
