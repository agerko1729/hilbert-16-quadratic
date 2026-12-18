import SingleArm261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch.Mixed
variable {r s : ℝ}
def street (r : ℝ) := pair 1 1 (9/8) (-1/2) r (27/16+r)
theorem stroll (hr : r∈Icc (-1/4:ℝ) (1/4)) : Arm (9/8) (-1/2) r (27/16+r) ∧
    E (9/8) (-1/2) r (27/16+r)=0 ∧ street r∈Pair.mixed := by
  have he : E (9/8) (-1/2) r (27/16+r)=0 := by unfold E;ring
  have ha : Arm (9/8) (-1/2) r (27/16+r) := by
    refine ⟨by norm_num,by linarith only [hr.1],by linarith only [hr.1],by linarith only [hr.2],?_⟩
    unfold sign L
    linarith only [hr.2]
  exact ⟨ha,he,ha.strict zero_lt_one zero_lt_one he (by nlinarith only [hr.2,sq_nonneg r])⟩
theorem across (hr : r∈Icc (-1/4:ℝ) (1/4)) (hs : s∈Icc (-1/4:ℝ) (1/4)) :
    JoinedIn Pair.mixed (street r) (street s) := by
  let R := Binest.Simul.mix r s
  have hh (t) (ht : t∈unitInterval) : R t∈Icc (-1/4:ℝ) (1/4) := by
    have h := sub_nonneg.mpr ht.2
    unfold R Binest.Simul.mix
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hr.1 h,mul_le_mul_of_nonneg_left hs.1 ht.1]
    linarith only [mul_le_mul_of_nonneg_left hr.2 h,mul_le_mul_of_nonneg_left hs.2 ht.1]
  have hc : Continuous R := Binest.Simul.blending _ _
  have h := path (fun _=>1) (fun _=>1) (fun _=>9/8) (fun _=> -1/2) R (fun t=>27/16+R t)
    (fun _ _ => ⟨continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_const,hc.continuousAt,
      continuousAt_const.add hc.continuousAt⟩) (fun t ht => ⟨by norm_num,(stroll (hh _ ht)).2.2⟩)
  simpa [R,Binest.Simul.start,Binest.Simul.finish,street] using h
def stop := street (-1/4)
theorem reach {v k A m r u : ℝ} (w : Sector A m r u) (hv : 0<v) (hk : 0<k) (he : A-1<2*m*r) :
    JoinedIn Pair.mixed (pair v k A m r u) stop :=
  aligned_joins w ((stroll (r:= -1/4) (by norm_num)).1.sector (by norm_num)) he
    (by norm_num) hv hk zero_lt_one zero_lt_one
end Chambers.Twin.Branch.Mixed