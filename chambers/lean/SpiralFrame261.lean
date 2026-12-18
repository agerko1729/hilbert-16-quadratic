import SpiralWeb261
import SpiralExclude261

/-! Transfer of the radial comparison while retaining the
horizontal line as a separating axis at infinity. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g F G : Coeff} {p u : Plane} {M : Matrix2} {K : Set Plane}

def Separated (f : Coeff) := ∀ v w, ang f v = 0 → ang f w = 0 →
    0 < radial f (v,0)*radial f (w,0) → 0 < v.2*w.2 → wedge v w = 0

def StrictFar (f g : Coeff) (p : Plane) := ∀ v, ang f v = 0 → v.2 ≠ 0 →
    0 < handed g p*wedge (hom g v 0) (hom f v 0)

theorem ang_negative (f : Coeff) (v : Plane) : ang (-f) v = -ang f v := by
  rw [←neg_one_smul ℝ f,smul_ang,neg_one_mul]

theorem Separated.neg (h : Separated f) : Separated (-f) := by
  have he (v : Plane) : radial (-f) (v,0) = -radial f (v,0) := by
    rw [←neg_one_smul ℝ f,smul_radial,neg_one_mul]
  simpa only [Separated,ang_negative,neg_eq_zero,he,neg_mul_neg] using h

theorem StrictFar.neg (h : StrictFar f g p) : StrictFar (-f) (-g) p := by
  have he (f : Coeff) (v : Plane) : hom (-f) v 0 = -hom f v 0 := by
    rw [←neg_one_smul ℝ f,smul_hom,neg_one_smul]
  have hn (v w : Plane) : wedge (-v) (-w) = wedge v w := by simp [wedge]
  simpa only [StrictFar,ang_negative,neg_eq_zero,neg_handed,he,hn] using h

theorem Separated.same (h : Separated f) (hF : Pushes M u f F) (v w : Plane)
    (hv : Affine.sq v = 1) (hw : Affine.sq w = 1) (ha : ang F v = 0) (hb : ang F w = 0)
    (hc : radial F (v,0) < 0) (hd : radial F (w,0) < 0)
    (he : 0 < (act (inv M) v).2*(act (inv M) w).2) : v = w := by
  have hf (p : Plane) (hu : Affine.sq p = 1) (ha : ang F p = 0) (ht : radial F (p,0) < 0) :
      ang f (act (inv M) p) = 0 ∧ radial f (act (inv M) p,0) < 0 := by
    have hp : p ≠ 0 := by intro h; simp [h,Affine.sq] at hu
    constructor
    · rw [hF.inverse.angular,ha,mul_zero]
    have hr := hF.inverse.rad_root ha
    rw [hu,one_mul] at hr
    rw [hr]
    exact mul_neg_of_pos_of_neg (sq_pos (hF.inverse.act_ne hp)) ht
  obtain ⟨ha,hc⟩ := hf v hv ha hc
  obtain ⟨hb,hd⟩ := hf w hw hb hd
  have hh := h _ _ ha hb (mul_pos_of_neg_of_neg hc hd) he
  rw [act_wedge] at hh
  rcases Equator.antipodal hv hw ((mul_eq_zero.mp hh).resolve_left hF.inverse.nonsingular) with h|h
  · exact h.symm
  rw [h,show act (inv M) (-v) = -(act (inv M) v) by ext <;> simp [act] <;> ring] at he
  change 0 < (act (inv M) v).2*(-(act (inv M) v).2) at he
  exact (he.not_ge (by nlinarith only [sq_nonneg (act (inv M) v).2])).elim

theorem place_closed (h : IsClosed K) (hm : Pushes M u f g) : IsClosed (place M u '' K) := by
  let j := fun v => act (inv M) (v-u)
  have hc : Continuous j := by unfold j act; fun_prop
  have he : place M u '' K = j ⁻¹' K := by
    ext v
    constructor
    · rintro ⟨p,hp,rfl⟩
      change act (inv M) (act M p + u-u) ∈ K
      rwa [add_sub_cancel_right,inv_act _ _ hm.nonsingular]
    intro hv
    exact ⟨j v,hv,by unfold place j; rw [act_inv _ _ hm.nonsingular,sub_add_cancel]⟩
  rw [he]
  exact h.preimage hc

theorem AxisWeb.frame (h : AxisWeb g p K) (hF : Pushes M u f F) (hG : Pushes M u g G)
    (ho : act M p+u = 0) (hd : determinant M = (jac g p).1.2)
    (ht : 0 < tr g p) (hsep : Separated f) (hfar : StrictFar f g p) :
    ∃ S Y, Spiral G S ∧ Horizon F G S Y := by
  let S := place M u '' K
  let Y := fun v => (act (inv M) v).2
  have he (q : Plane) : place M u q = act M (q-p) := by
    rw [act_sub,place,show u = -act M p by exact eq_neg_of_add_eq_zero_right ho]
    rfl
  have hh (v : Plane) (hv : v ≠ 0) : reaches S v ∨ Y v ≠ 0 ∧ 0 ≤ ang G v := by
    let w := act (inv M) v
    have hw : act M w = v := act_inv _ _ hF.nonsingular
    rcases h.covers _ (hF.inverse.act_ne hv) with ⟨r,hr,hk⟩|⟨hy,hp⟩
    · left
      refine ⟨r,hr,p+r • w,hk,?_⟩
      rw [he,add_sub_cancel_left,act_scale,hw]
    right
    refine ⟨hy,?_⟩
    rw [←hw,hG.angular,hd]
    exact hp
  have hr := rotor_push h.zero h.focus hG ho (by rw [←hd]; exact mul_self_pos.mpr hG.nonsingular)
  refine ⟨S,Y,⟨hr,place_closed h.closed hG,?_,?_,fun v hv => (hh v hv).imp_right And.right⟩,
    (by unfold Y act; fun_prop),fun v hv hz => (hh v hv).resolve_right (fun h' => h'.1 hz),?_,hsep.same hF⟩
  · rintro _ ⟨q,hq,rfl⟩
    have hv : vel G (place M u q) = act M (vel g q) := hG.forward q
    rw [spin,hv,he,act_wedge,hd]
    exact h.turns _ hq
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨z,hz,hw,h₀,hK⟩ := h.through _ hq
    obtain ⟨y,e,hy,he,hw',hg⟩ := motion_place hG hz hw
    refine ⟨y,hy,hw',?_,?_⟩
    · rw [←he,hg,h₀]
    intro t
    obtain ⟨t,rfl⟩ := e.surjective t
    exact ⟨_,hK t,(hg t).symm⟩
  intro v hv hy
  let w := act (inv M) v
  have hw : act M w = v := act_inv _ _ hF.nonsingular
  have ha : ang f w = 0 := by rw [hF.inverse.angular,hv,mul_zero]
  have hh := hfar _ ha hy
  rw [handed,mul_assoc] at hh
  rw [←hw,hG.boundary,hF.boundary,act_wedge,hd]
  exact pos_of_mul_pos_right hh ht.le

end Chambers.Wheel
