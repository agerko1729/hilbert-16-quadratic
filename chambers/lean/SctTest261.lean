import SctFace261
import SecBands261
import SecRise261

/-! Generic ceiling and simplicity in the signed sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole falling)
variable {f : Coeff} {A : Matrix2} {u : Plane} {G H : Set Plane} {c : RChart}

theorem center (h : Pushes A u f (Perturb.coefficients c.field)) (he : vel f 0=0) :
    c.field.eval u=0 ∧ c.field.trace u=tr f 0 := by
  have h₁ := h.forward 0
  have h₂ := (h.eigenvalues 0).1
  simp only [he,act_zero,zero_add] at h₁ h₂
  rw [←field_eval,Perturb.field_coefficients] at h₁
  rw [←field_trace,Perturb.field_coefficients] at h₂
  exact ⟨h₁,h₂⟩

theorem Generic.ceiling (h : Generic f) (he : vel f 0=0) (ht : 0<tr f 0) :
    Tests.Ceiling (field f) 0 := by
  obtain ⟨A,u,c,_,hp,hc,hy,hb⟩ := h.witness
  apply Tests.Ceiling.unpush hp
  rw [act_zero,zero_add,Perturb.field_coefficients]
  exact hc.ceiling hb hy (ht.trans_eq (center hp he).2.symm)

theorem Generic.clean (h : Generic f) (he : vel f 0=0) (ht : 0<tr f 0)
    (hr : Tests.Robust f 0) : Tests.Clean (field f) 0 := by
  obtain ⟨A,u,c,_,hp,hc,hy,hb⟩ := h.witness
  have hh := hr.push hp
  rw [act_zero,zero_add] at hh
  apply Tests.Clean.unpush hp
  rw [act_zero,zero_add,Perturb.field_coefficients]
  obtain ⟨he',ht'⟩ := center hp he
  exact hc.stable hb he' hy (ht.trans_eq ht'.symm) hh

theorem Generic.two_clean (h : Generic f) (hs : Sole f) (ht : 0<tr f 0)
    (hg : (field f).PeriodicOrbit G) (hh : (field f).PeriodicOrbit H) (hne : G≠H) : ¬neutral f := by
  have hb : Tests.Robust f 0 := by
    intro R _ _ hh'
    exact (hne ((hh' _ hg (hs.surrounds _ hg)).symm.trans (hh' _ hh (hs.surrounds _ hh)))).elim
  exact (h.clean hs.1 ht hb).no_neutral hs.surrounds

theorem low (h : Pushes A u f (Perturb.coefficients c.field)) (hk : falling f) : alone c.field u := by
  intro n he _ ht
  let v := act (inv A) (n-u)
  have hw : act A v+u=n := by unfold v;rw [act_inv _ _ h.nonsingular,sub_add_cancel]
  have hh := h.inverse.forward n
  have hn : vel (Perturb.coefficients c.field) n=0 := by rwa [←field_eval,Perturb.field_coefficients]
  rw [hn,act_zero,←sub_eq_add_neg,←act_sub] at hh
  have ht' := (h.eigenvalues v).1
  rw [hw,←field_trace,Perturb.field_coefficients] at ht'
  have hv : v=0 := by by_contra H;exact (hk v hh H).not_ge (ht.trans_eq ht')
  simpa only [hv,act_zero,zero_add] using hw.symm

theorem Sector.opposed (h : Sector f) (he : vel f 0=0) (ht : 0≤tr f 0) (hk : falling f) :
    Tests.Narrow (field f) 0 ∧ Tests.Clean (field f) 0 := by
  obtain ⟨A,u,c,_,hp,hc,hy⟩ := h.witness
  obtain ⟨he',ht'⟩ := center hp he
  have h' := hc.strict he' hy (ht.trans_eq ht'.symm) (low hp hk)
  constructor
  · apply Tests.Narrow.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact h'.subsingle hy
  apply Tests.Clean.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
  exact h'.clean

end Chambers.Sct
