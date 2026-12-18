import CrowdFair261
import BinestCarry261

/-! Cooling both occupied marks to the first zero of trace
keeps all finite stations fixed. The old disks are trapping. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Offset (Raw)
open Tests (At Present)
open Affine (wedge)
open Parity (shear_zero_iff shear_det shear_trace)
variable {p : Raw} {m n : Plane} {s : ℝ}

def target (p : Raw) (m : Plane) := -tr p.make m/m.2
def cold (p : Raw) (m n : Plane) := max (target p m) (target p n)
theorem target_eq (hy : m.2≠0) :
    tr (shear p s).make m=(s-target p m)*m.2 := by
  rw [shear_trace,sub_mul,target,div_mul_cancel₀ _ hy];ring
theorem target_bound (h : Oval p) (hz : vel p.make m=0) (hy : m.2≠0)
    (hd : p.d*m.2≤0) : -p.B<target p m := by
  have hh := congrArg Prod.snd hz
  simp [vel,hom,Raw.make] at hh
  have he : (target p m+p.B)*m.2^2=(1+2*p.q)*p.g-p.d*m.2 := by
    unfold target
    simp [tr,Raw.make]
    field_simp
    linear_combination -(1+2*p.q)*hh
  have ht := mul_pos (show 0<1+2*p.q by linarith only [h.lo]) h.offset
  have hv : 0<(target p m+p.B)*m.2^2 := by rw [he];linarith only [ht,hd]
  linarith only [pos_of_mul_pos_left hv (sq_nonneg _)]

theorem shear_oval (h : Oval p) (ht : s∈Icc (-p.B) 0) : Oval (shear p s) := by
  have hg : (p.B+s)^2+4*(1-p.q)*p.C<0 := by
    linarith only [h.gap,pow_le_pow_left₀ (show 0≤p.B+s by linarith only [ht.1])
      (show p.B+s≤p.B by linarith only [ht.2]) 2]
  exact ⟨h.lo,h.hi,hg,h.offset⟩
theorem shear_simple (hs : SimpleZeros p.make) (s : ℝ) : SimpleZeros (shear p s).make := by
  intro v hv
  rw [shear_det]
  exact hs v ((shear_zero_iff _ _ _).mp hv)
theorem shear_full (hf : Full p.make) (s : ℝ) : Full (shear p s).make :=
  fun m n he => hf m n (fun v hv => he v ((shear_zero_iff _ _ _).mpr hv))
theorem shear_wedge (p : Raw) (m : Plane) (s : ℝ) :
    wedge (vel p.make m) (vel (shear p s).make m)= -s*(m.1*m.2+p.g)^2 := by
  simp [wedge,shear,Raw.make,vel,hom];ring
theorem hand (p : Raw) (m : Plane) : Wheel.handed p.make m=tr p.make m*m.2 := by
  simp [Wheel.handed,Affine.jac,Raw.make]

theorem shear_at (h : At p.make m) (hy : m.2≠0) (ht : s∈Icc (target p m) 0)
    (hs : SimpleZeros p.make) (hi : ¬badInfinity (shear p s).make) : At (shear p s).make m := by
  have hz := (shear_zero_iff p s m).mpr h.zero
  have hd : 0<det (shear p s).make m := by rw [shear_det];exact h.det
  refine ⟨hz,hd,?_⟩
  rcases ht.1.eq_or_lt with he|he
  · left;rw [field_trace,target_eq hy,he,sub_self,zero_mul]
  have hh := target_eq (p:=p) (s:=0) hy
  simp only [shear_zero,zero_sub] at hh
  have hu := mul_pos (neg_pos.mpr (he.trans_le ht.2)) (sq_pos_of_ne_zero hy)
  have ha : 0<tr p.make m*tr (shear p s).make m := by
    rw [hh,target_eq hy]
    linarith only [mul_pos hu (sub_pos.mpr he)]
  apply Binest.carry h.showUp h.zero ha hz hd (shear_simple hs s) hi
  intro K hK v hv
  refine ⟨fun hq => hK.sole hv ((shear_zero_iff _ _ _).mp hq),?_⟩
  rw [hand,hh,shear_wedge]
  exact mul_nonneg (by linarith only [hu]) (mul_nonneg (neg_nonneg.mpr ht.2) (sq_nonneg _))

namespace Both
variable (h : Both p m n)
include h
theorem range : cold p m n∈Ioc (-p.B) 0 := by
  refine ⟨?_,max_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.trace.1) h.hiY.le)
    (div_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h.trace.2) h.loY.le)⟩
  rcases le_total p.d 0 with ht|ht
  · exact (target_bound h.toOval h.top.zero h.hiY.ne' (mul_nonpos_of_nonpos_of_nonneg ht h.hiY.le)).trans_le (le_max_left _ _)
  exact (target_bound h.toOval h.bot.zero h.loY.ne (mul_nonpos_of_nonneg_of_nonpos ht h.loY.le)).trans_le (le_max_right _ _)
theorem cool (ht : s∈Icc (cold p m n) 0) : Both (shear p s) m n := by
  have ho := shear_oval h.toOval ⟨h.range.1.le.trans ht.1,ht.2⟩
  exact ⟨ho,shear_full h.full _,shear_simple h.simple _,
    shear_at h.top h.hiY.ne' ⟨(le_max_left _ _).trans ht.1,ht.2⟩ h.simple ho.infinity,
    shear_at h.bot h.loY.ne ⟨(le_max_right _ _).trans ht.1,ht.2⟩ h.simple ho.infinity,h.hiY,h.loY⟩
theorem touch :
    ∃q,Both q m n ∧ (tr q.make m=0 ∨ tr q.make n=0) ∧
      JoinedIn (TraceWall.locus 1 (-1)) (p.make,m,n) (q.make,m,n) := by
  let r := cold p m n
  refine ⟨shear p r,h.cool (left_mem_Icc.mpr h.range.2),?_,?_⟩
  · rcases max_choice (target p m) (target p n) with he|he
    · left;rw [target_eq h.hiY.ne',show r=_ from he,sub_self,zero_mul]
    right;rw [target_eq h.loY.ne,show r=_ from he,sub_self,zero_mul]
  have hc : Continuous (fun v : ℝ => ((shear p (v*r)).make,m,n)) := by unfold shear Raw.make;fun_prop
  apply JoinedIn.ofLine hc.continuousOn (by simp) (by simp)
  rintro _ ⟨v,hv,rfl⟩
  exact (h.cool ⟨by simpa using mul_le_mul_of_nonpos_right hv.2 h.range.2,
    mul_nonpos_of_nonneg_of_nonpos hv.1 h.range.2⟩).point
end Both
end Chambers.Fence.Crowd
