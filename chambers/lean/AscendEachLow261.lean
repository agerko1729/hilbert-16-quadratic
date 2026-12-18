import AscendEachLight261

/-! Two segments of descent in the initial-gap plane.
    They protect the saddle arcs up to the common axis. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
variable {x : U} {p : Params} {t z : ℝ}

def Quiet (x : U) (p : Params) := Close x p → ¬Danger p

theorem full (h : Close x p) (hd : 0≤depth p) (hq : Quiet x p) : Clear p :=
  ⟨hq h,h.flip.calm (.inl ((depth_sign h.side.mirror).mp ((depth_back h.side).mpr hd)))⟩

theorem Strong.up (h : Strong p) {a d : ℝ} (ha : 0<a) (hd : 0≤d) (hu : d≤depth p) :
    margin p a d :=
  ⟨(mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sub_pos.mpr h.span.1)).trans_le hd,hu.trans_lt h.span.2.2⟩

def slide (p : Params) (t : ℝ) := target p p.A (depth p-t)
def raise (p : Params) (z t : ℝ) := target p (p.A+t) (depth p-z*t)

theorem Interior.slide (h : Interior x p) (ha : p.A≤a₁ p.q) (ht : 0≤t) (hd : t≤depth p)
    (hv : t≤ -opening p) (hq : ∀s∈Ioc 0 t,Quiet x (OneEach.slide p s)) :
    Interior x (OneEach.slide p t) := by
  apply along h (A:=fun _=>p.A) (D:=fun s=>depth p-s) ht continuous_const (by fun_prop) rfl (by simp)
  intro s hs he
  have hn := sub_nonneg.mpr (hs.2.trans hd)
  have hu := sub_lt_self (depth p) hs.1
  have hf : width p p.A (depth p-s)≤0 := by unfold width opening at *;linarith only [hs.2,hv]
  exact to_left h.1 he ha hu (h.1.up h.1.pos hn hu.le) hf
    (full he ((orient he).1.trans_ge hn) (hq s hs))

theorem Interior.raise (h : Interior x p) (hz : 0<z) (hv : z≤speed p)
    (hj : z<speed p ∨ opening p=0) (ht : 0≤t) (hd : z*t≤depth p)
    (hF : (speed p-z)*t≤opening p) (ha : p.A+t≤1)
    (hq : ∀s∈Ioc 0 t,Quiet x (OneEach.raise p z s)) : Interior x (OneEach.raise p z t) := by
  apply along h (A:=fun s=>p.A+s) (D:=fun s=>depth p-z*s) ht (by fun_prop) (by fun_prop) (by simp) (by simp)
  intro s hs he
  have hn := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hs.2 hz.le).trans hd)
  have hu := sub_le_self (depth p) (mul_pos hz hs.1).le
  have hm : width p (p.A+s) (depth p-z*s)=opening p-(speed p-z)*s := by unfold width opening;ring
  have hf : 0≤width p (p.A+s) (depth p-z*s) := by
    rw [hm,sub_nonneg]
    exact (mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hv)).trans hF
  have hg : width p (p.A+s) (depth p-z*s)<opening p ∨ width p (p.A+s) (depth p-z*s)=0 := by
    rcases hj with hj|hj
    · exact .inl (hm.trans_lt (sub_lt_self _ (mul_pos (sub_pos.mpr hj) hs.1)))
    exact .inr (le_antisymm ((hm.trans_le (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hv) hs.1.le))).trans_eq hj) hf)
  have hi := (ordered h.1.left h.1.right).2.2
  exact expand h.1 he (le_add_of_nonneg_right hs.1.le) (by linarith only [ha,hs.2,hi]) (.inl hu)
    (h.1.up (add_pos h.1.pos hs.1) hn hu) hf hg (full he ((orient he).1.trans_ge hn) (hq s hs))

theorem light_cross (h : Interior x p) (hd : 0<depth p) (hf : 0≤opening p) (hv : p.q≤2/3) : Balanced x := by
  have hs := h.1.plank.choose_spec.rate
  have he : depth p≤(1-p.A)*speed p := sub_nonneg.mp hf
  have ha := pos_of_mul_pos_left (hd.trans_le he) hs.le
  let z := depth p/(1-p.A)
  have hz := div_pos hd ha
  have hu : z*(1-p.A)=depth p := div_mul_cancel₀ _ ha.ne'
  have hj : z≤speed p := (div_le_iff₀ ha).mpr (he.trans_eq (mul_comm _ _))
  have hk : (speed p-z)*(1-p.A)=opening p := by unfold opening;linarith only [hu]
  have hh := h.raise hz hj (hj.lt_or_eq.imp_right fun h=>by rw [←hk,h,sub_self,zero_mul])
    ha.le hu.le hk.le (by linarith only []) (fun _ _ w=>(automatic' w hv).1)
  apply all_matched hh
  exact (orient hh.close).1.trans (sub_eq_zero.mpr hu.symm)

theorem light_settle (h : Interior x p) (ha : p.A≤1) (hv : p.q≤2/3) : Balanced x := by
  rcases le_or_gt (depth p) 0 with hd|hd
  · exact light h ⟨ha,.inl hv⟩ hd
  rcases le_or_gt 0 (opening p) with hf|hf
  · exact light_cross h hd hf hv
  have ht : -opening p≤depth p := by
    have he := mul_nonneg (sub_nonneg.mpr ha) h.1.plank.choose_spec.rate.le
    unfold opening;linarith only [he]
  have hr := h.slide (ha.trans (ordered h.1.left h.1.right).2.2.le) (neg_pos.mpr hf).le ht le_rfl
    (fun _ _ w=>(automatic' w hv).1)
  have he : opening (slide p (-opening p))=0 := by
    unfold slide
    rw [(orient hr.close).2.1]
    unfold width opening;ring
  rcases ((orient hr.close).1.trans_ge (sub_nonneg.mpr ht)).eq_or_lt with h₀|h₀
  · exact all_matched hr h₀.symm
  exact light_cross hr h₀ he.ge hv

theorem low_q (h : Interior x p) (hq : p.q≤2/3) : Balanced x := by
  rcases le_total p.A 1 with ha|ha
  · exact light_settle h ha hq
  simpa only [mirrorX_twice] using (light_settle h.flip ((div_le_one h.1.pos).mpr ha) hq).flip

end Chambers.Ascend.Duets.OneEach