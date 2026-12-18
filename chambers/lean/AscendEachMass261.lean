import AscendEachLow261

/-! An interior chamber without a matched pair must approach
    a unit return at the infimum of this weighted imbalance. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
variable {x : U} {p : Params} {t z : ℝ}

def mass (p : Params) := Real.exp p.A*depth p
def trouble (x : U) (p : Params) : Set Base := {v | Close x (fit p v) ∧ Danger (fit p v)}
def Alert (x : U) (p : Params) := base p∈closure (trouble x p)
def QuietBelow (x : U) (p : Params) := ∀v∈trouble x p,mass p<mass (fit p v)

theorem QuietBelow.later (h : QuietBelow x p) {v : Base} (hm : mass (fit p v)≤mass p) :
    QuietBelow x (fit p v) := fun w hw=>hm.trans_lt (h _ hw)

theorem small_mass (hd : 0≤depth p) (hz : depth p≤z) (ht : 0≤t)
    (h : Close x (raise p z t)) : mass (raise p z t)≤mass p := by
  have he : depth (raise p z t)=depth p-z*t := (orient h).1
  have hr : depth p-z*t ≤ Real.exp (-t)*depth p := by
    linarith only [mul_le_mul_of_nonneg_right hz ht,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) hd]
  unfold mass
  rw [he,show (raise p z t).A=p.A+t from rfl]
  calc
    _ ≤ Real.exp (p.A+t)*(Real.exp (-t)*depth p) := mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
    _ = _ := by rw [←mul_assoc,←Real.exp_add,add_neg_cancel_right]

theorem less_mass (ht : 0≤t) (h : Close x (slide p t)) : mass (slide p t)≤mass p := by
  unfold mass
  rw [show depth (slide p t)=depth p-t from (orient h).1]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ ht) (Real.exp_pos _).le

theorem quiet_cross (h : Interior x p) (hd : 0<depth p) (hf : 0≤opening p) (hv : QuietBelow x p) : Balanced x := by
  have hs := h.1.plank.choose_spec.rate
  have he : depth p≤(1-p.A)*speed p := sub_nonneg.mp hf
  have ha := pos_of_mul_pos_left (hd.trans_le he) hs.le
  let z := depth p/(1-p.A)
  have hz := div_pos hd ha
  have hu : z*(1-p.A)=depth p := div_mul_cancel₀ _ ha.ne'
  have hj : z≤speed p := (div_le_iff₀ ha).mpr (he.trans_eq (mul_comm _ _))
  have hk : (speed p-z)*(1-p.A)=opening p := by unfold opening;linarith only [hu]
  have hr : depth p≤z := by linarith only [hu,mul_pos h.1.pos (show 0<z from hz)]
  have H : ∀s∈Ioc 0 (1-p.A),Quiet x (raise p z s) := fun s h₁ w h₂=>
    (hv _ ⟨w,h₂⟩).not_ge (small_mass hd.le hr h₁.1.le w)
  have hh := h.raise hz hj (hj.lt_or_eq.imp_right fun h=>by rw [←hk,h,sub_self,zero_mul])
    ha.le hu.le hk.le (by linarith only []) H
  apply all_matched hh
  exact (orient hh.close).1.trans (sub_eq_zero.mpr hu.symm)

theorem quiet_go (h : Interior x p) (hq : 2/3<p.q) (hd : 0<depth p) (hv : QuietBelow x p) : Balanced x := by
  by_cases ha : 2≤p.A
  · have hf : p.flipped.A≤1/2 := (div_le_iff₀ h.1.pos).mpr (by linarith only [ha])
    simpa only [mirrorX_twice] using (light h.flip ⟨hf.trans (by norm_num),.inr hf⟩
      ((depth_back h.1.toLargerSide).mpr hd.le)).flip
  have hA : p.A≤a₁ p.q := (le_of_not_ge ha).trans ((le_div_iff₀ (sub_pos.mpr h.1.right)).mpr
    (by linarith only [hq]))
  rcases le_or_gt 0 (opening p) with hf|hf
  · exact quiet_cross h hd hf hv
  have hQ : ∀t>0,Quiet x (slide p t) := fun _ ht w hn=>(hv _ ⟨w,hn⟩).not_ge (less_mass ht.le w)
  rcases le_or_gt (depth p) (-opening p) with ht|ht
  · have hr := h.slide hA hd.le le_rfl ht (fun t h=>hQ t h.1)
    exact all_matched hr ((orient hr.close).1.trans (sub_self _))
  have hr := h.slide hA (neg_pos.mpr hf).le ht.le le_rfl (fun t h=>hQ t h.1)
  have hu : opening (slide p (-opening p))=0 := by
    unfold slide;rw [(orient hr.close).2.1]
    unfold width opening;ring
  exact quiet_cross hr ((orient hr.close).1.trans_gt (sub_pos.mpr ht)) hu.ge
    (hv.later (less_mass (neg_pos.mpr hf).le hr.close))

theorem trouble_close : closure (trouble x p)⊆closure (slice x p) :=
  closure_minimal (fun _ h=>h.1) isClosed_closure

theorem Alert.close (h : Alert x p) : Close x p := trouble_close h

structure Minimal (x : U) (p : Params) : Prop where
  alert : Alert x p
  least : ∀v∈slice x p,0≤depth (fit p v) → mass p≤mass (fit p v)

theorem mass_cont (p : Params) : Continuous (fun v=>mass (fit p v)) := by
  simp only [mass,depth,slack,Shelf.red,fit,Params.θ,Params.k,Params.t];fun_prop

theorem minimum (h : Interior x p) (hq : 2/3<p.q) (hd : 0<depth p) (hn : ¬Balanced x) :
    ∃r,Minimal x r := by
  have hi : ¬QuietBelow x p := fun he=>hn (quiet_go h hq hd he)
  unfold QuietBelow at hi
  push Not at hi
  obtain ⟨v,hv,_⟩ := hi
  have hc := (compact_slice (x:=x) (p:=p) (Subset.refl _)).of_isClosed_subset isClosed_closure trouble_close
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn ⟨_,subset_closure hv⟩ (mass_cont p).continuousOn
  refine ⟨fit p w,hw,fun u hu hd=>?_⟩
  by_contra! he
  have hi : QuietBelow x (fit p u) := fun z hz=>he.trans_le (hmin (subset_closure hz))
  exact hn (hd.eq_or_lt.elim (fun he=>all_matched hu he.symm) (fun he=>quiet_go hu hq he hi))

end Chambers.Ascend.Duets.OneEach