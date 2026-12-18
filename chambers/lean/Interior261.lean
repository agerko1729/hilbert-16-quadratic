import Equator261
import Incident261
import Orbital261
import Equilibrium261

/-! At nonpositive leading degree any circuit lies in the affine chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Equator
open Chambers.Affine

theorem proportional {p q : Plane} (hp : p ≠ 0) (h : wedge p q = 0) :
    ∃ t : ℝ, q = t • p := by
  have ha := (sq_pos hp).ne'
  refine ⟨(p.1*q.1+p.2*q.2)/Affine.sq p,?_⟩
  unfold wedge at h
  apply Prod.ext
  · change q.1 = ((p.1*q.1+p.2*q.2)/Affine.sq p)*p.1
    field_simp
    unfold Affine.sq
    linear_combination -p.2*h
  · change q.2 = ((p.1*q.1+p.2*q.2)/Affine.sq p)*p.2
    field_simp
    unfold Affine.sq
    linear_combination p.1*h

theorem antipodal {p q : Plane} (hp : Affine.sq p = 1) (hq : Affine.sq q = 1) (h : wedge p q = 0) :
    q = p ∨ q = -p := by
  obtain ⟨t,rfl⟩ := proportional (fun h => by simp [h,Affine.sq] at hp) h
  have ht : t^2 = 1 := by
    change (t*p.1)^2 + (t*p.2)^2 = 1 at hq
    unfold Affine.sq at hp
    linear_combination hq - t^2*hp
  rcases (mul_eq_zero.mp (show (t-1)*(t+1) = 0 by linarith only [ht])) with he|he
  · left; rw [show t = 1 by linarith,one_smul]
  right; rw [show t = -1 by linarith,neg_one_smul]

theorem scalar_zero {f : Coeff} {p q : Plane} (hp : p ≠ 0) (ha : ang f p = 0)
    (h : wedge q p = 0) : ang f q = 0 := by
  obtain ⟨t,rfl⟩ := proportional hp (show wedge p q = 0 by unfold wedge at *; linarith)
  have he : ang f (t • p) = t^3 * ang f p := by simp [ang,hom]; ring
  rw [he,ha,mul_zero]

theorem barrier {f : Coeff} {p q v : Plane} {z : ℝ → Space}
    (e : Arc f (p,0) (q,0) z) (ht : ∀ t, (z t).2 = 0)
    (hv : wedge p v ≠ 0) (ha : ang f v = 0) : q ≠ -p := by
  rintro rfl
  let L : Space → ℝ := fun x => wedge p v * wedge x.1 v
  have hc : Continuous L := by unfold L wedge; fun_prop
  have h₁ : 0 < L (p,0) := mul_self_pos.mpr hv
  have h₂ : L (-p,0) < 0 := by
    have he : L (-p,0) = -L (p,0) := by simp [L,wedge]; ring
    rw [he]; exact neg_neg_of_pos h₁
  obtain ⟨s,hs⟩ := ((hc.continuousAt.tendsto.comp e.start).eventually
    (eventually_gt_nhds h₁)).exists
  obtain ⟨t,hst,htt⟩ := ((eventually_gt_atTop s).and
    ((hc.continuousAt.tendsto.comp e.stop).eventually (eventually_lt_nhds h₂))).exists
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc' hst.le (hc.comp e.orbit.cont).continuousOn
    ⟨htt.le,hs.le⟩
  have hn : v ≠ 0 := by intro h; simp [h,wedge] at hv
  have hm := (e.orbit.boundary_rate u (ht u)).2
  rw [scalar_zero hn ha ((mul_eq_zero.mp hu).resolve_left hv)] at hm
  norm_num at hm

theorem cannot_return {f : Coeff} {a : Space} {z : ℝ → Space}
    (e : Arc f a a z) (ht : ∀ t, (z t).2 = 0) : False := by
  have hm := e.orbit.boundary_increase ht
  have h₁ : primitive f a ≤ primitive f (z 0) :=
    le_of_tendsto ((continuous_primitive _).continuousAt.tendsto.comp e.start)
      ((eventually_lt_atBot 0).mono fun t h => (hm h).le)
  have h₂ : primitive f (z 1) ≤ primitive f a :=
    ge_of_tendsto ((continuous_primitive _).continuousAt.tendsto.comp e.stop)
      ((eventually_gt_atTop 1).mono fun t h => (hm h).le)
  exact (hm zero_lt_one).not_ge (h₂.trans h₁)

theorem data {f : Coeff} {p : Plane} (h : saddle f (p,0)) :
    Affine.sq p = 1 ∧ p ≠ 0 ∧ ang f p = 0 ∧ 0 < turn f p * radial f (p,0) := by
  have hu : Affine.sq p = 1 := by simpa [Affine.sq] using h.1.1
  obtain ⟨hn,ha⟩ := boundary_zero hu h.2.1
  exact ⟨hu,hn,ha,(h.2.2.resolve_left (fun ht => (lt_irrefl _ ht.1))).2⟩

theorem excludes {f : Coeff} (hi : ¬ badInfinity f) (hl : leadingTag f ≠ 2)
    {a b : Space} {z : ℝ → Space} (e : Arc f a b z) (ha : saddle f a) (hb : saddle f b)
    (ht : ∀ t, (z t).2 = 0) : False := by
  obtain ⟨p,s⟩ := a
  obtain ⟨q,t⟩ := b
  have hh : (Prod.snd ∘ z) = fun _ => (0:ℝ) := funext ht
  have hs : s = 0 := tendsto_nhds_unique
    (continuous_snd.continuousAt.tendsto.comp e.start) (by rw [hh]; exact tendsto_const_nhds)
  have ht' : t = 0 := tendsto_nhds_unique
    (continuous_snd.continuousAt.tendsto.comp e.stop) (by rw [hh]; exact tendsto_const_nhds)
  subst s
  subst t
  obtain ⟨hp,hn,hh,hp'⟩ := data ha
  obtain ⟨hq,_,hj,hq'⟩ := data hb
  obtain ⟨⟨v,hv,hv'⟩,hw⟩ := single hi hl hn hh hp'
  rcases antipodal hp hq (hw q hj hq') with h|h
  · subst q
    exact cannot_return e ht
  exact barrier e ht hv hv' h

end Chambers.Equator

namespace Chambers.Network

variable {f : Coeff} (N : Network f)

theorem height : N.Invariant Prod.snd (fun z => -radial f z) := by
  have hc : Continuous (fun z => -radial f z) := by unfold radial hom; fun_prop
  refine ⟨fun _ _ => continuous_snd.continuousAt,fun _ _ => hc.continuousAt,
    fun _ _ _ e => hc.comp e.orbit.cont,?_,?_⟩
  · intro i j z e t
    exact (e.orbit.W t).congr_deriv (by unfold compact; ring)
  intro a ha hw
  rcases (N.isSaddle ha).2.2 with h|h
  · exact (h.1.ne' hw).elim
  exact neg_ne_zero.mpr (right_ne_zero_of_mul h.2.ne')

def Interior : Prop := ∀ p ∈ N.support, 0 < p.2

theorem interior (hi : ¬ badInfinity f) (hl : leadingTag f ≠ 2) : N.Interior := by
  have he := N.height.sided fun _ _ _ e ht =>
    Equator.excludes hi hl e.toArc (N.isSaddle e.left) (N.isSaddle e.right) ht
  rcases he with he|he
  · exact he
  obtain ⟨a,ha⟩ := N.inhabit
  exact ((he a (N.knot_mem ha)).not_ge (N.isSaddle ha).1.2).elim

end Chambers.Network