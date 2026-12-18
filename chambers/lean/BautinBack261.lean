import BautinExtract261
import OppNest261

/-! Every opposite orbit is hyperbolic in the larger chart.
The marked residue vanishes, so the offset comparison applies. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open FourCycles (Params DoubleParams)
variable {q c : ℝ} {f : Coeff}

def back (p : Params) : DoubleParams := ⟨p.q,p.C,-p.A,-p.e,p.j⟩
def bounce : Matrix2 := ((1,0),(0,-1))

theorem reflected (p : Params) : Pushes bounce 0 (model p) (Offset.form (back p)) := by
  constructor
  · simp [bounce,determinant,wedge]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero]
  ext <;> simp [back,Offset.form,model,act,bounce,hom,sub_eq_add_neg]
  ring

theorem back_R (p : Params) (y : ℝ) : (back p).R y=p.R (-y) := by
  change ((back p).field.eval (-((-p.A)/(1+2*p.q))/y,y)).1=_
  rw [←Offset.form_field,field_eval]
  simp [Params.R,Params.xNull,vel,hom,back,Offset.form,div_eq_mul_inv]
  ring

theorem Wide.back_shape (h : Wide q c) : Opposite.Shape (back (opposite q c)) := by
  let p := opposite q c
  have ha : 0<p.A := h.hp.1
  have hv : p.R p.A=0 := by
    have he := h.alpha
    change -p.R p.A/(1+p.A)=0 at he
    rw [div_eq_zero_iff] at he
    exact neg_eq_zero.mp (he.resolve_right (by linarith))
  refine ⟨⟨neg_neg_of_pos ha,h.index,h.upper.ne,(show q≠ -1 by linarith [h.positive]),h.lower.ne'⟩,
    sub_pos.mpr h.upper,?_⟩
  unfold DoubleParams.V
  rw [back_R,show -(back p).K=p.A from neg_neg _,hv,neg_zero,zero_div]

theorem Wide.not_one (h : Wide q c) {m : Plane} (he : vel (Offset.form (back (opposite q c))) m=0) :
    m.2≠1 := by
  let p := opposite q c
  intro hh
  have hy := congrArg Prod.snd he
  change (vel (Offset.form (back p)) m).2=0 at hy
  simp [vel,hom,Offset.form,back,hh] at hy
  have hx : m.1=p.xNull (-1) := by
    unfold Params.xNull
    have hq : 0<p.q := h.positive
    field_simp at hy ⊢
    linarith only [hy]
  have hr := congrArg Prod.fst he
  change (vel (Offset.form (back p)) m).1=0 at hr
  simp [vel,hom,Offset.form,back,hx,hh] at hr
  have he : p.R (-1)=0 := by unfold Params.R;linarith only [hr]
  exact h.beta (show p.β=0 by simp [Params.β,he])

theorem Wide.hyper (h : Wide q c) : ¬neutral (model (opposite q c)) := by
  let p := opposite q c
  let f := Offset.form (back p)
  have hm := reflected p
  have hh : ¬neutral f := by
    apply Capture.nonneutral_of_hyperbolic
    intro G hG
    obtain ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩ := hG
    let L : FourCycles.Loop (field f) := ⟨z,hz,hmo,T,hT,hper⟩
    obtain ⟨v,hv,hs⟩ := L.encloses
    have hz' : vel f v=0 := (field_eval _ _).symm.trans hv
    have hg : (field f).PeriodicOrbit (range z) := ⟨z,hz,hmo,⟨T,hT,hper⟩,rfl⟩
    have hp : 0<v.2 := by
      by_contra! hn
      have hx : act bounce (v.1,-v.2)+0=v := by ext <;> simp [bounce,act]
      have hz := hm.forward (v.1,-v.2)
      rw [hx,hz'] at hz
      have he : vel (model p) (v.1,-v.2)=0 := by
        apply (show LeftInverse (act (inv bounce)) (act bounce) from fun t => inv_act _ t hm.nonsingular).injective
        rw [act_zero,hz]
      have h₁ := Sky.axial h.toRange h.positive h.endneg (neg_nonneg.mpr hn) he
      have h₂ : Wheel.Hyperbola.center (opposite q c)=shift q c := by
        have hc := h.damping
        have hq := h.positive
        ext <;> simp [Wheel.Hyperbola.center,shift,opposite,A,scale]
        field_simp
      have h₃ : hm.conjugacy.symm.map v=shift q c :=
        (hm.conjugacy.map.symm_apply_eq.mpr hx.symm).trans (h₁.trans h₂)
      exact Free.pull hm.conjugacy.symm (h₃.symm ▸ h.toRange.free) _ hg hs
    have ht := h.not_one hz'
    change (field (Offset.form (back p))).eval v=0 at hv
    change (field (Offset.form (back p))).PeriodicOrbit _ at hg
    change (field (Offset.form (back p))).hyperbolic _
    rw [Offset.form_field] at hv hg ⊢
    exact h.back_shape.hyperbolic hp ht hv hs hg
  exact fun he => hh (hm.orbital.carry_neutral he)

theorem neutral_scale {s : ℝ} (hs : s≠0) (he : neutral f) : neutral (s • f) := by
  rcases lt_or_gt_of_ne hs with hn|hp
  · simpa only [smul_smul,mul_neg,mul_one,neg_neg] using scale_neutral (neg_pos.mpr hn) (reverse_neutral he)
  exact scale_neutral hp he

theorem Wide.nonneutral (h : Wide q c) : ¬neutral (F (pick q c)) := fun he =>
  h.hyper (h.toRange.push.orbital.carry_neutral
    (neutral_scale h.nz (h.horizontal_push.inverse.orbital.carry_neutral he)))

end Chambers.Bautin
