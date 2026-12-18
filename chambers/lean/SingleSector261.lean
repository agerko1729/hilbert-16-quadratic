import SingleAligned261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {a : Pair} {v k A m r u : ℝ}
abbrev model (v k A m r u : ℝ) := P v k A (r*u) (2*m+r) (u-A+2*m*r)
structure Sector (A m r u : ℝ) : Prop where
  width : 1<A
  scale : A<u
  roots : m^2<u
  other : 2*m+r<0
  skew : r≠0
  first : sign A m r u<0

theorem Sector.neg (w : Sector A m r u) (hv : 0<v) (hk : 0<k) :
    delta (wall v k A m r u)<0 := by
  have hs : 0<r^2-2*m*r+u := by nlinarith only [sq_nonneg (r-m),w.roots]
  rw [discriminant (zero_lt_one.trans w.width).ne']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr w.roots)) (sq_pos_of_pos hs)

theorem Sector.full (w : Sector A m r u) (hv : 0<v) (hk : 0<k) :
    (P v k A (r*u) (2*m+r) (u-A+2*m*r)).RailData := by
  have hA := (zero_lt_one.trans w.width).ne'
  refine ⟨good hv hk w.width,?_,?_,?_⟩
  · exact div_ne_zero (mul_ne_zero hk.ne' (mul_ne_zero w.skew ((zero_lt_one.trans w.width).trans w.scale).ne')) hA
  · have he : 0<u*r^2-2*A*m*r+A^2 := by
      nlinarith only [sq_nonneg (m*r-A),mul_pos (sub_pos.mpr w.roots) (sq_pos_of_ne_zero w.skew)]
    apply pos_of_mul_pos_left _ (sq_nonneg A)
    rw [transverse hA];exact mul_pos (mul_pos (mul_pos hv (sq_pos_of_pos hk)) (sub_pos.mpr w.scale)) he
  exact ((Pair.delta_eq _ (v*k*(2*m+r)) 0).trans_ne (w.neg hv hk).ne)

theorem pack (ha : a.RailData) (hb : 0<a.β) (hi : angularTag (a.form (-a.β))=1)
    (hf : Hopf.first (a.form (-a.β)) (1,0)<0) :
    ∃ v k A m r u,0<v ∧ 0<k ∧ Sector A m r u ∧
      a=P v k A (r*u) (2*m+r) (u-A+2*m*r) := by
  obtain ⟨v,k,A,h,d,V,hv,hk,hA,he⟩ := scale_parameters ha.good
  have hA₀ := zero_lt_one.trans hA
  obtain ⟨r,hr⟩ := direction (h:=h) (d:=d) (V:=V) hv hk hA₀.ne'
  let m := (d-r)/2
  let u := A+V-2*m*r
  have he' : a=P v k A (r*u) (2*m+r) (u-A+2*m*r) := by
    rw [he];congr 1 <;> simp only [u,m] <;> linarith only [hr]
  have hβ : -a.β=v*k*(2*m+r) := by rw [he'];simp [P]
  have hB := neg_of_mul_neg_right (hβ ▸ neg_neg_of_pos hb) (mul_pos hv hk).le
  have hF : a.form (-a.β)=wall v k A m r u := by rw [hβ,he'];rfl
  have hs : sign A m r u < 0 := by
    rw [hF,wall,Branch.first hv hk hA₀.ne'] at hf
    exact neg_of_mul_neg_right hf (sq_nonneg _)
  have hd : delta (a.form (-a.β))<0 := by
    have hn := (a.delta_eq 0 (-a.β)).trans_ne ha.delta
    rcases lt_or_gt_of_ne hn with hn|hn
    · exact hn
    change (if 0<delta (a.form (-a.β)) then 3 else 1)=(1:ℕ) at hi
    rw [ite_eq_left hn] at hi;omega
  rw [hF,discriminant hA₀.ne'] at hd
  have hu : m^2<u := sub_neg.mp (neg_of_mul_neg_right (neg_of_mul_neg_left hd (sq_nonneg _)) (by positivity))
  have ht : 0≤u*r^2-2*A*m*r+A^2 := by
    nlinarith only [sq_nonneg (A-m*r),mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg r)]
  have hp := mul_pos ha.cross (sq_pos_of_pos hA₀)
  rw [he',transverse hA₀.ne'] at hp
  have hu' := sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left hp ht) (by positivity))
  exact ⟨v,k,A,m,r,u,hv,hk,⟨hA,hu',hu,hB,(by intro h; exact ha.skew (by simp [he',P,h])),hs⟩,he'⟩

theorem wall_eq (v k A m r u : ℝ) :
    (model v k A m r u).form (-(model v k A m r u).β)=wall v k A m r u := by
  simp [wall,F,model,P]

theorem Sector.half (w : Sector A m r u) (hv : 0<v) (hk : 0<k) :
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
theorem Sector.line (w : Sector A m r u) (hv : 0<v) (hk : 0<k)
    (p : Plane) (hn : p≠0) (ha : ang (wall v k A m r u) p=0) :
    p.1=k*r*p.2 ∧ p.2≠0 := by
  have hA := (zero_lt_one.trans w.width).ne'
  have he : ang (wall v k A m r u) p =
      v*(p.1-k*r*p.2)*((p.1-k*m*p.2)^2+(u-m^2)*k^2*p.2^2) := by
    simp [ang,hom,wall,F,Pair.form,P]
    field_simp;ring
  rw [he] at ha
  have h₂ : p.2≠0 := by
    intro he
    simp [he,hv.ne'] at ha
    exact hn (Prod.ext ha he)
  have hq := mul_pos (mul_pos (sub_pos.mpr w.roots) (sq_pos_of_pos hk)) (sq_pos_of_ne_zero h₂)
  have hh := (mul_eq_zero.mp ha).resolve_right (add_pos_of_nonneg_of_pos (sq_nonneg _) hq).ne'
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hv.ne'),h₂⟩

end Chambers.Twin.Branch.Mixed