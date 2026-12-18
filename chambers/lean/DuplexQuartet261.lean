import DuplexContact261

/-! The auxiliary orbit on the opposite side is compulsory
in the strong two-source chart. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
variable {p : Params} {m n : Plane}
def project (p : Params) (v : ℝ) :=
  p.q*(p.A*p.t)^2*(1-v)^4-(1-p.A)*(p.A*p.t)*v*(1-v)^3+
    (p.j-p.A*p.t)*v^2*(1-v)^2+p.e*v^3*(1-v)+p.C*v^4
theorem Bay.exists_upper (h : Bay p) : ∃m, p.field.eval m=0 ∧ 0<m.2 := by
  have ha : 0<project p 0 := by
    have := h.q;have := h.A;have := h.t
    simp [project];positivity
  have hb : project p 1<0 := by simpa [project] using h.C
  have hc : Continuous (project p) := by unfold project;fun_prop
  obtain ⟨v,hv,hh⟩ := intermediate_value_Ioo' (show (0:ℝ)≤1 by norm_num) hc.continuousOn ⟨hb,ha⟩
  have hn := sub_pos.mpr hv.2
  let r := v/(1-v)
  have hr := div_pos hv.1 hn
  have he : quartic p r*(1-v)^4=project p v := by
    unfold quartic project r
    field_simp
  rw [value hr.ne',hh] at he
  have hg := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hn.ne'))).resolve_left (pow_ne_zero _ hr.ne')
  exact ⟨(p.xNull r,r),by rw [p.field_nullcline hr.ne',hg];rfl,hr⟩

theorem Bay.exists_lower (h : Bay p) : ∃m,p.field.eval m=0 ∧ m.2<0 := by
  let u := p.flipConjugacy h.A.ne'
  obtain ⟨m,hm,hy⟩ := h.flip.exists_upper
  obtain ⟨v,rfl⟩ := u.map.surjective m
  have he := u.symm.equilibrium hm
  rw [show u.symm.map (u.map v)=v from u.map.symm_apply_apply _] at he
  exact ⟨v,he,neg_pos.mp ((div_pos_iff_of_pos_right h.A).mp hy)⟩

def Below (p : Params) := ∀y∈Ico (-1) 0,0<p.R y
theorem Hub.down (h : Hub p) : Below p := fun y hy =>
  h.enter y ⟨hy.1,hy.2.le.trans h.A.le⟩ hy.2.ne
theorem Bay.down (h : Bay p) (hb : Below p) (he : p.field.eval m=0) (hy : m.2<0) :
    m.2< -1 ∧ 0<p.field.det m ∧ p.field.trace m<0 := by
  obtain ⟨_,_,hv,hd,ht⟩ := Ascend.zero_form h.ascend he
  have hr : m.2< -1 := lt_of_not_ge (fun ha => (hb _ ⟨ha,hy⟩).ne' hv)
  refine ⟨hr,?_,?_⟩
  · rw [hd];exact mul_pos (neg_pos.mpr hy) (h.ascend.negative hr hv (hb _ ⟨le_rfl,by norm_num⟩).le)
  rw [ht,Params.h]
  exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans h.A)) (by linarith)) hy

theorem Bay.ends (h : Bay p) (hb : Below p) (he : p.field.eval m=0) (hy : 0<m.2)
    (hd : 0<p.field.det m) (hr : ∀v, p.field.eval v=0 → 0<v.2 → v=m) :
    ∃n, Ends (asRaw p) m n ∧ tr (model p) n<0 := by
  obtain ⟨n,hn,ht⟩ := h.exists_lower
  have ha := h.down hb hn ht
  let hg := (p.flipConjugacy h.A.ne')
  refine ⟨n,⟨h.oval,hy,ht,(Ascend.evalu _ _).symm.trans he,(Ascend.evalu _ _).symm.trans hn,?_,?_,?_⟩,
    (Ascend.trace _ _).symm.trans_lt ha.2.2⟩
  · change 0<det (model p) m
    rw [←field_det,spec];exact hd
  · change 0<det (model p) n
    rw [←field_det,spec];exact ha.2.1
  intro z hz
  have he' := (Ascend.evalu _ _).trans hz
  rcases lt_or_gt_of_ne (h.off he') with hx|hx
  swap
  · exact .inl (hr _ he' hx)
  right
  have ho : 0<p.flipped.R p.flipped.A := by
    rw [p.flipped_R h.A.ne',show -p.A*p.flipped.A= -1 by unfold Params.flipped;field_simp [h.A.ne']]
    exact div_pos (hb _ ⟨le_rfl,by norm_num⟩) (sq_pos_of_pos h.A)
  have hv {z : Plane} (he : p.field.eval z=0) (hx : z.2<0) : p.flipped.A≤(hg.map z).2 :=
    (div_le_div_iff_of_pos_right h.A).mpr (show (1:ℝ)≤ -z.2 by linarith only [(h.down hb he hx).1])
  apply hg.map.injective
  exact (h.flip.marked ho (hg.equilibrium hn) (hv hn ht)).2.2 _ (h.flip.A.trans_le (hv he' hx))
    (hv he' hx) (hg.equilibrium he')

theorem Hub.ends (h : Hub p) (he : p.field.eval m=0) (hy : 0<m.2) :
    ∃n, Ends (asRaw p) m n ∧ tr (model p) n<0 :=
  h.toBay.ends h.down he hy (h.toBay.marked h.front he (h.above he hy)).1
    (fun _ hv ht => h.only hv he ht hy)

theorem Hub.four (h : Hub p) (v : Ascend.Stack p m) : 4≤(field (model p)).cycles.encard := by
  obtain ⟨n,hr,ht⟩ := h.ends v.low.zero v.low.pos
  obtain ⟨G,hg,hs⟩ := carries_iff.mp (hr.forced_bottom ht)
  have ha := Return.orbit_isolated (nonneutral (v.regular h.toBay.ascend)) hg
  have hh : G∉(field (model p)).nest m := by
    intro he
    obtain ⟨x,hx⟩ : G.Nonempty := by obtain ⟨z,_,_,_,rfl⟩ := hg;exact range_nonempty z
    have hh := ((side hg he.2.2).resolve_right (fun ho => hr.high.not_gt ho.1)).2 _ hx
    exact hh.not_gt (((side hg hs).resolve_left (fun ho => hr.low.not_gt ho.1)).2 _ hx)
  have hc : (insert G ((field (model p)).nest m)).encard≤(field (model p)).cycles.encard :=
    encard_mono (insert_subset ha (fun _ hx => hx.1))
  rw [encard_insert_of_notMem hh,spec] at hc
  rw [spec]
  exact (show (4:ℕ∞)≤(p.field.nest m).encard+1 by
    convert add_le_add_right v.count 1 using 1 <;> norm_num [add_comm]).trans hc
end Chambers.Fence.Two