import HighBoost261
import HighCut261

/-! A fixed rectangular frame for varying the transverse
linear coefficient and the intercept of the nonreal secant. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel Chart.Pair
variable (a : Chambers.Twin.Pair) (M : Matrix2)

def vary (r : ℝ) := {a with ρ := r}
def lam (e : ℝ) := (M.1.2*a.g*a.ρ+M.2.2*e)/determinant M
def frameOffset (e : ℝ) : Plane := (M.1.1*a.lam M e,-M.1.2*a.lam M e)
def dest (e : ℝ) := change M (a.frameOffset M e) (a.form e)
def img (e : ℝ) (p : Plane) := act M p+a.frameOffset M e

structure Frame : Prop where
  direct : 0 < determinant M
  k : ∀ u e, 1 < change M u (a.form e) 3
  c : ∀ u e, change M u (a.form e) 5 < 0
  second : ∀ p, (act M (hom (a.form 0) p 0)).2 = (act M p).1*(act M p).2

theorem hom_same (e t r : ℝ) : Same ((a.vary r).form e) (a.form t) := by
  intro v; simp [vary,form,hom]

theorem same_push {f g F G : Coeff} {u w : Plane} (h : Same f g)
    (hF : Pushes M u f F) (hG : Pushes M w g G) : Same F G := by
  intro v
  rw [←act_inv M v hF.nonsingular,hF.boundary,hG.boundary,h]

theorem axes {f g : Coeff} (h : Same f g) : f 3 = g 3 ∧ f 5 = g 5 := by
  have hv := congrArg Prod.fst (h (1,0))
  have hw := congrArg Prod.fst (h (0,1))
  simpa [hom] using And.intro hv hw

theorem frame_all {e : ℝ} (hf : a.form e ∈ U) (hp : profile (a.form e) = (3,0,2,0)) :
    ∃ M, a.Frame M := by
  have ht := (Zeros.profile_index hf).2
  simp only [profile,Zeros.counts,Prod.mk.injEq] at hp
  have hd : leadingTag (a.form e) = 2 := by omega
  let g := Chart.transform (a.form e)
  have hg : Chart.Form g := Chart.form hf hp.1 (by omega)
  obtain ⟨M,u,hm,hM,hj⟩ := Chart.normalize hf hp.1 (by omega)
  have hh : leadingTag g = 2 := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hd
  obtain ⟨hk,hc,_⟩ := hg.tags.resolve_left (by rintro ⟨_,_,_,he⟩;omega)
  have hl (v : Plane) (t : ℝ) : Same (change M v (a.form t)) g :=
    same_push M (a.hom_same t e a.ρ) (change_spec _ _ _ hm.ne') hM
  refine ⟨M,hm,fun v t => (axes (hl v t)).1.symm ▸ hk,fun v t => (axes (hl v t)).2.symm ▸ hc,?_⟩
  intro p
  rw [show hom (a.form 0) p 0 = hom (a.form e) p 0 from a.hom_same 0 e a.ρ _,←hM.boundary]
  change (hom g _ _).2 = _
  simp [hom,hg.1.2.2.1,hg.1.2.2.2.1,hg.1.2.2.2.2]

namespace Frame
variable {a M} (h : a.Frame M)
include h

theorem at_vary (r : ℝ) : (a.vary r).Frame M := by
  have hu (u : Plane) (t : ℝ) := axes (same_push M (a.hom_same t 0 r)
    (change_spec M u _ h.direct.ne') (change_spec M u _ h.direct.ne'))
  refine ⟨h.direct,fun u t => (hu u t).1.symm ▸ h.k u 0,
    fun u t => (hu u t).2.symm ▸ h.c u 0,?_⟩
  intro p; rw [a.hom_same 0 0 r,h.second]

theorem push (e : ℝ) : Pushes M (a.frameOffset M e) (a.form e) (a.dest M e) :=
  change_spec _ _ _ h.direct.ne'

theorem square : M.2.2*a.v = M.1.1*M.1.2 := by
  simpa [act,form,hom] using h.second (1,0)

theorem normal (ha : a.Good) (hm : a.μ ≠ 0) : M.2.2 ≠ 0 ∧ M.1.1 ≠ 0 ∧ M.1.2 ≠ 0 := by
  have hz : M.2.2 ≠ 0 := by
    intro he
    have hv := h.second (0,1)
    simp [form,act,hom,he,hm,ha.1.ne'] at hv
    have hu := h.direct
    simp [determinant,wedge,he,hv] at hu
  have hb : M.1.1*M.1.2 ≠ 0 := h.square ▸ mul_ne_zero hz ha.2.1.ne'
  exact ⟨hz,left_ne_zero_of_mul hb,right_ne_zero_of_mul hb⟩

theorem law (e : ℝ) (q : Plane) :
    (vel (a.dest M e) q).2 = q.1*q.2+M.1.1*M.1.2*((a.lam M e)^2-1) := by
  obtain ⟨p,rfl⟩ := surj_frame (h.push e) q
  have hv := h.second p
  have he : a.lam M e*determinant M = _ := div_mul_cancel₀ _ h.direct.ne'
  rw [(h.push e).forward,a.motion]
  unfold determinant wedge at he
  simp [hom,form,act] at hv
  simp only [act,frameOffset,Prod.fst_add,Prod.snd_add]
  linear_combination hv - h.square - p.2*he

theorem chart (e : ℝ) : Chart.Form (a.dest M e) :=
  ⟨Chart.rectangular (h.law e),.inr ⟨h.k _ _,h.c _ _⟩⟩

theorem parameter (e : ℝ) : a.dest M e 6 = M.1.1*M.1.2*((a.lam M e)^2-1) := by
  have hv := h.law e 0
  simpa [vel,hom] using hv

theorem continuous_dest : Continuous (a.dest M) := by
  apply continuous_iff_continuousAt.mpr
  intro e
  exact change_contAt continuousAt_const (by unfold frameOffset lam;fun_prop) a.cont.continuousAt h.direct.ne'

end Frame
end Chambers.Twin.Pair
