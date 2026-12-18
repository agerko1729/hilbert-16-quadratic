import AscendBend261

/-! A decaying displacement of the comparison graph allows
a strict forcing inequality in just one coefficient. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
open Ascend (Base fit)
variable {p r : Params} {y : ℝ} (u : Flight r)

def bendK (p : Params) (c : ℝ) (v : Base) :=
  let x := v.1
  let a := v.2.1
  let d := c*(1-x)
  (1-2*p.k*a-p.k*d+x*a+d*x-v.2.2)*x^2+
    (1-p.A+(2*p.q-1+x)*off p)*x*(1-x)+
    (-g p-2*p.q*dip p+x*(g p-dip p))*(1-x)^2

def bendTest (p r : Params) (c : ℝ) (v : Base) :=
  v.1*errorE p r v.2+(1-v.1)*errorJ p r v.2+c*bendK p c v

theorem bend_eq (hq : p.q=r.q) (hc : p.C=r.C) (c : ℝ) (hy : 0<y) :
    res p (u.bend c y) y-u.bendRate c y*Flight.run p (u.bend c y) y=
      (1+y)*bendTest p r c (u.sheet y) := by
  have hd := excess_diff hq hc (u.tangent y) (u.ratioTerm y) y
  have he : u.ratioTerm y*Flight.run r (u.tangent y) y=res r (u.tangent y) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [he,sub_self,sub_zero] at hd
  change _ = errorE p r (u.sheet y).2*y+errorJ p r (u.sheet y).2 at hd
  have ht : (1+y)*bendTest p r c (u.sheet y)=
      errorE p r (u.sheet y).2*y+errorJ p r (u.sheet y).2+(1+y)*c*bendK p c (u.sheet y) := by
    simp only [bendTest,Flight.sheet,Flight.wing]
    field_simp;ring
  rw [ht,←hd]
  simp only [bendK,Flight.sheet,Flight.wing,Flight.bend,Flight.bendRate,res,Flight.run]
  field_simp;ring

theorem Beyond.test (h : Beyond p r) (c : ℝ) (v : Base) :
    bendTest p r c v=v.1*(p.e-r.e)+(1-v.1)*(p.j-r.j)+c*bendK p c v := by
  have hg : g p=g r := by simp only [g,h.q,h.A]
  have ho : off p=off r := by simp only [off,h.q,h.A]
  have hl : dip p=dip r := by simp only [dip,hg,h.q]
  simp only [bendTest,errorE,errorJ,hg,ho,hl,h.A,sub_self,zero_mul,mul_zero,add_zero,sub_zero]

theorem bend_cont (p r : Params) :
    Continuous (fun z : Base × (ℝ × Base) => bendTest (fit p z.1) r z.2.1 z.2.2) := by
  simp only [bendTest,errorE,errorJ,bendK,off,dip,g,fit,Params.k]
  fun_prop

theorem bend_fails (h : Beyond p r) (hp : Ascend.LargerSide p) {v : Base} (hv : v∈u.swept)
    (hz : bendTest p r 0 v≤0) :
    (r.j<p.j → 0<bendK p 0 v) ∧ (r.e<p.e → bendK p 0 v<0) := by
  obtain ⟨hx,hy⟩ := u.swept_mem hv
  rw [h.test,zero_mul,add_zero] at hz
  constructor
  · intro hj
    have he : v.1=1 := by
      by_contra hn
      exact hz.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg hx (sub_nonneg.mpr h.e))
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hy hn)) (sub_pos.mpr hj)))
    have hk := u.swept_high hv he
    obtain ⟨hs,_,hl,_⟩ := u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg
    have eq : p.k=r.k := by simp [Params.k,h.q]
    simp [bendK,he,hk,eq]
    linarith only [hs,hl]
  intro he
  have hj : v.1=0 := by
    by_contra hn
    exact hz.not_gt (add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hx (Ne.symm hn)) (sub_pos.mpr he))
      (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h.j)))
  simp only [bendK,hj]
  have hg := hp.g_pos
  have hq := hp.left
  have hd : 0<dip p := div_pos hg (by positivity)
  nlinarith only [hg,mul_pos hq hd]

theorem bend_exists (h : Beyond p r) (hp : Ascend.LargerSide p) :
    ∃ c, ∀ v∈u.swept, 0<bendTest p r c v := by
  obtain ⟨d,hd⟩ : ∃ d : ℝ, ∀ v∈u.swept, bendTest p r 0 v≤0 → 0<d*bendK p 0 v := by
    rcases h.either with he|hj
    · exact ⟨-1,fun v hv hz => mul_pos_of_neg_of_neg (by norm_num) ((bend_fails u h hp hv hz).2 he)⟩
    exact ⟨1,fun v hv hz => mul_pos zero_lt_one ((bend_fails u h hp hv hz).1 hj)⟩
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v∈u.swept, v∈u.swept → 0<t → 0<bendTest p r (t*d) v := by
    apply u.swept_compact.eventually_forall_of_forall_eventually
    intro v hv
    have hc : Continuous (fun z : ℝ × Base => bendTest p r (z.1*d) z.2) := by
      unfold bendTest errorE errorJ bendK
      fun_prop
    rcases lt_or_ge 0 (bendTest p r 0 v) with hpos|hn
    · have hh : 0<bendTest p r (0*d) v := by simpa
      exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds hh)).mono (fun _ h _ _ => h)
    have hk : Continuous (fun z : ℝ × Base => d*bendK p (z.1*d) z.2) := by unfold bendK;fun_prop
    have hpos : 0<d*bendK p (0*d) v := by simpa using hd v hv hn
    filter_upwards [hk.continuousAt.eventually_mem (Ioi_mem_nhds hpos)] with z ha hv ht
    rw [h.test,mul_assoc]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (u.swept_mem hv).1 (sub_nonneg.mpr h.e))
        (mul_nonneg (sub_nonneg.mpr (u.swept_mem hv).2) (sub_nonneg.mpr h.j))) (mul_pos ht ha)
  obtain ⟨t,ht,hv⟩ := (eventually_mem_nhdsWithin.and
    (hb.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨t*d,fun v h => hv v h h ht⟩

end Chambers.Bautin.Sky
