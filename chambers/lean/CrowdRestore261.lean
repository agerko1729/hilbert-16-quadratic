import CrowdTriple261

/-! Recovery from the reciprocal-root chart. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Three
variable {w : Binest.Data} {t : ℝ}

theorem recover (h : Sinks w t) : ∃p∈pool, form p=w.F t := by
  let K := w.A/w.q - (w.X-w.Y-w.A)
  let Z := t/w.B - w.q*(w.A+w.X-w.Y)
  let M := w.q*(w.X-w.Y)+Z
  let R := w.q*w.A+M
  let C := min (Z/(1+w.q)) (min (w.q*w.A*K/M) (4*(1-w.q)*w.q*w.A*w.X*(-w.Y)/R^2))
  have hq := h.lo
  have ha := h.A
  have hb := h.B
  have he : w.q*K=(1+w.q)*w.A-w.q*(w.X-w.Y) := by unfold K;field_simp;ring
  have hr : w.B*R=t := by unfold R M Z;field_simp;ring
  have hdiff := (diff w) ▸ sub_pos.mpr (h.beginR.trans h.endL)
  have hk : 0<K := by
    have hd := pos_of_mul_pos_right hdiff (add_pos ha hb).le
    apply pos_of_mul_pos_right _ hq.le
    rw [he]
    linarith only [hd,mul_pos (add_pos zero_lt_one hq) hb]
  have h₁ : w.B*(1+w.q)<Z := by
    have hh := h.beginR
    rw [←hr,right_form] at hh
    apply lt_of_mul_lt_mul_left _ hb.le
    unfold Binest.Data.P Binest.Data.D R M at hh
    linarith only [hh]
  have hz := (mul_pos hb (add_pos zero_lt_one hq)).trans h₁
  have hm : 0<M := add_pos (mul_pos hq (sub_pos.mpr (h.toRoots.Y.trans h.toRoots.X))) hz
  have hp : 0<R := add_pos (mul_pos hq ha) hm
  have h₂ : w.B*M<w.q*w.A*K := by
    have hh := h.endL
    rw [←hr,left_form] at hh
    unfold Binest.Data.P Binest.Data.D R at hh
    linarith only [hh,congrArg (fun x=>w.A*x) he]
  have h₃ : w.B*R^2<4*(1-w.q)*w.q*w.A*w.X*(-w.Y) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    have hh := h.oval.gap
    change t^2+4*(1-w.q)*(w.q*w.A*w.X*w.B*w.Y)<0 at hh
    rw [←hr] at hh
    linarith only [hh]
  have hc : w.B<C := lt_min ((lt_div_iff₀ (add_pos zero_lt_one hq)).mpr h₁)
    (lt_min ((lt_div_iff₀ hm).mpr h₂) ((lt_div_iff₀ (sq_pos_of_pos hp)).mpr h₃))
  let p : P := (w.A,w.X-w.A,-w.Y-w.X,K,Z,w.B/C)
  refine ⟨p,⟨ha,sub_pos.mpr h.ax,sub_pos.mpr h.xy,hk,hz,div_pos hb (hb.trans hc),
    (div_lt_one (hb.trans hc)).mpr hc⟩,?_⟩
  have hF : F p=w.X := by unfold F A p;dsimp only;ring
  have hE : E p= -w.Y := by rw [E,hF];unfold p;dsimp only;ring
  have hA : A p=w.A := rfl
  have hK : k p=K := rfl
  have hZ : z p=Z := rfl
  have hQ : q p=w.q := by
    rw [q,hF,hE,hA,hK]
    have hv : 0<w.X+-w.Y-w.A+K := by linarith only [h.ax,h.toRoots.Y,hk]
    apply (div_eq_iff hv.ne').mpr
    linarith only [he]
  have hM : u p=M := by rw [u,hQ,hF,hE,hZ];unfold M;ring
  have hR : rate p=R := by rw [rate,hQ,hA,hM]
  have hC : cap p=C := by rw [cap,hZ,hQ,hA,hF,hE,hK,hM,hR]
  have hD : D p=w.B := by rw [D,hC];exact div_mul_cancel₀ _ (hb.trans hc).ne'
  rw [form,data,hQ,hA,hF,hE,hD,neg_neg,arg,hD,hR,hr]
end Chambers.Fence.Crowd.Three
