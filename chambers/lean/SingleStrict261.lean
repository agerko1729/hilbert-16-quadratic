import SingleDown261
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Node.Elliptic (Testable direct_tags)
variable {a : Pair}
private theorem hi : (1:ℝ)^2=1 := by norm_num
private theorem hj : (-1:ℝ)^2=1 := by norm_num

theorem RailData.confined (h : a.RailData) (ha : angularTag (a.form 0)=1)
    (hb : 0<a.β) (hf : a.quantity<0) (ho : Absent (a.form (-a.β)) (-1,0))
    (hv : AlignMark.descends (a.form (-a.β)) (1,0)) : a.Pure := by
  apply h.pure_test ha hb hf ho
  let e := -a.β
  have ht : tr (a.form e) (1,0)=0 := by simp [rate,e]
  have hc := a.frame hi e
  have hd := a.regular_axis (e:=e) h.good hi
  have hr := rotates h.good hi le_rfl ht.ge (by rw [ht];linarith only [hd])
  have hm := mark_index h.good hi e

  have hh := hv.push hc (by rw [direct];exact zero_lt_one)
  rw [base hi] at hh
  exact Node.Elliptic.descends_test hh (fun q hq _ => hr.rot q hq) (simple_push hc (h.simple e))
    hr.base (Frames.transport hc (h.inf e).1)
end Chambers.Twin.Pair
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {v k A m r u : ℝ}
def E (A m r u : ℝ) := 2*(u-A+2*m*r)-A

theorem Sector.strict (w : Sector A m r u) (hv : 0<v) (hk : 0<k)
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
  have hf : (model v k A m r u).Pure := by
    apply hs.confined ha hb hc
    · rwa [wall_eq]
    rw [wall_eq]
    intro p hp hn
    left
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
        nlinarith only [sq_nonneg (m*r-A),mul_pos (sub_pos.mpr w.roots) (sq_pos_of_ne_zero w.skew)]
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
  have hp := hf.inside
  rw [Pair.ride,wall_eq] at hp
  exact hp
end Chambers.Twin.Branch.Mixed