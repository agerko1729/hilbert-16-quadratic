import SingleSkeleton261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {v k A m r u : ℝ}
structure Arm (A m r u : ℝ) : Prop where
  width : 1<A
  scale : A<u
  roots : m^2<u
  other : 2*m+r<0
  first : sign A m r u<0

theorem Arm.neg (w : Arm A m r u) (hv : 0<v) (hk : 0<k) :
    delta (wall v k A m r u)<0 := by
  have hs : 0<r^2-2*m*r+u := by nlinarith only [sq_nonneg (r-m),w.roots]
  rw [discriminant (zero_lt_one.trans w.width).ne']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr w.roots)) (sq_pos_of_pos hs)

theorem Arm.full (w : Arm A m r u) (hv : 0<v) (hk : 0<k) :
    (P v k A (r*u) (2*m+r) (u-A+2*m*r)).Skeleton := by
  have hA := (zero_lt_one.trans w.width).ne'
  refine ⟨good hv hk w.width,?_,?_⟩
  · have he : 0<u*r^2-2*A*m*r+A^2 := by
      by_cases hh : r=0
      · rw [hh];nlinarith only [sq_pos_of_ne_zero hA]
      nlinarith only [sq_nonneg (m*r-A),mul_pos (sub_pos.mpr w.roots) (sq_pos_of_ne_zero hh)]
    apply pos_of_mul_pos_left _ (sq_nonneg A)
    rw [transverse hA];exact mul_pos (mul_pos (mul_pos hv (sq_pos_of_pos hk)) (sub_pos.mpr w.scale)) he
  exact ((Pair.delta_eq _ (v*k*(2*m+r)) 0).trans_ne (w.neg hv hk).ne)

theorem Arm.half (w : Arm A m r u) (hv : 0<v) (hk : 0<k) :
    let a := model v k A m r u
    angularTag (a.form 0)=1 ∧ 0<a.β ∧ a.quantity<0 := by
  let a := model v k A m r u
  have hn := w.neg hv hk
  have ha : angularTag (a.form 0)=1 := by
    rw [a.angle_static 0 (-a.β),wall_eq]
    change (if 0<delta (wall v k A m r u) then 3 else 1)=1
    rw [ite_eq_right hn.not_gt]
  have hd : 0<a.β := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hv) hk) w.other
  have he : a.quantity<0 := by
    rw [Pair.quantity,wall_eq,wall,Branch.first hv hk (zero_lt_one.trans w.width).ne']
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (mul_pos hv hk)) w.first
  exact ⟨ha,hd,he⟩
theorem Arm.dark (w : Arm A m r u) (hv : 0<v) (hk : 0<k) (he : E A m r u=0) :
    Pair.Strict (wall v k A m r u) (1,0) := by
  have hA := (zero_lt_one.trans w.width).ne'
  intro p hp hn
  have ht : tr (wall v k A m r u) p =v*k*(2*m+r)*(1-p.1) := by
    unfold E at he
    simp [wall,F,Pair.form,P,tr]
    field_simp
    linear_combination k*p.2*he
  rw [ht]
  apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hv hk) w.other)
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  have hh : p.2*(A*(1-p.1)-2+k*r*u*p.2)=0 := by
    simp [wall,F,Pair.form,P,vel,hom] at h₁
    field_simp at h₁
    rw [mul_assoc] at h₁
    have h := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero hv.ne' (pow_ne_zero _ hk.ne'))
    linarith only [h]
  have hi : p.1^2-1+k*(2*m+r)*(1-p.1)*p.2+k^2*(u-A+2*m*r)*p.2^2=0 := by
    simp [wall,F,Pair.form,P,vel,hom] at h₂
    field_simp at h₂
    have h := (mul_eq_zero.mp h₂).resolve_left hv.ne'
    linarith only [h]
  rcases mul_eq_zero.mp hh with hy|hy
  · have hh : p.1≠1 := fun h => hn (Prod.ext h hy)
    rw [hy] at hi
    exact sub_pos.mpr (lt_of_le_of_ne (by nlinarith only [hi]) hh)
  have hV : 0<u-A+2*m*r := by unfold E at he; linarith only [he,w.width]
  have hJ : 0<(r*u)^2-A*(2*m+r)*r*u+A^2*(u-A+2*m*r) := by
    have h : 0<u*r^2-2*A*m*r+A^2 := by
      by_cases hh : r=0
      · rw [hh];nlinarith only [sq_pos_of_ne_zero hA]
      nlinarith only [sq_nonneg (m*r-A),mul_pos (sub_pos.mpr w.roots) (sq_pos_of_ne_zero hh)]
    linarith only [mul_pos (sub_pos.mpr w.scale) h]
  let z := (1-p.1)/2
  have hj : ((r*u)^2-A*(2*m+r)*r*u+A^2*(u-A+2*m*r))*z^2+
      (-(r*u)^2+(2*m+r)*r*u-2*A*(u-A+2*m*r))*z+(u-A+2*m*r)=0 := by
    unfold z
    linear_combination (r*u)^2/4*hi -
      ((2*m+r)*r*u*(1-p.1)+(u-A+2*m*r)*(k*r*u*p.2+2-A*(1-p.1)))/4*hy
  have hu : 0<(r*u)^2-(2*m+r)*r*u+2*A*(u-A+2*m*r) := by
    have hq := mul_nonneg (sub_pos.mpr w.width).le (sq_nonneg (r*u))
    have ht := mul_pos (sq_pos_of_ne_zero hA) hV
    apply pos_of_mul_pos_right _ (zero_lt_one.trans w.width).le
    linarith only [hJ,hq,ht]
  have hz : 0<z := pos_of_mul_pos_right (by linarith only [hj,hV,mul_nonneg hJ.le (sq_nonneg z)]) hu.le
  unfold z at hz
  linarith only [hz]
theorem Arm.strict (w : Arm A m r u) (hv : 0<v) (hk : 0<k)
    (he : E A m r u=0) (hx : 4*(A-1)≤(2*m+r)^2) : pair v k A m r u∈Pair.mixed := by
  obtain ⟨ha,hb,hc⟩ := w.half hv hk
  have hs := w.full hv hk
  have hA := (zero_lt_one.trans w.width).ne'
  have hd : 4*det (wall v k A m r u) (-1,0)≤tr (wall v k A m r u) (-1,0)^2 := by
    have hq : det (wall v k A m r u) (-1,0)=(2*v*k)^2*(A-1) := by
      rw [wall,F,Pair.index];unfold P;dsimp;field_simp;ring
    rw [hq,wall,trace₂]
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (2*v*k))]
  have ho := Pair.no_focus hd
  have hf : (model v k A m r u).Light := by
    apply hs.confined ha hb hc
    · rwa [wall_eq]
    rw [wall_eq]
    exact fun p hp hn => .inl (w.dark hv hk he p hp hn)
  have hp := hf.inside
  rw [Pair.ride,wall_eq] at hp
  exact hp

theorem Arm.sector (h : Arm A m r u) (he : r≠0) : Sector A m r u :=
  ⟨h.width,h.scale,h.roots,h.other,he,h.first⟩
end Chambers.Twin.Branch.Mixed