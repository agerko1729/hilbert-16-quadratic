import InletSlide261

/-! Shear crossings on each side of a test point.  The radius
    and the sheet may both change during the local test. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
open Chambers.Sct.Inlet.Sheet
variable {a:Sheet}
def Transfer (z:Steps×ℝ):=∀h:z.1.1.Valid,
    (0<D (out z.1,z.2) → ∃u<z.1.2,∃K,h.route.Crossing u z.2 K) ∧
    (D (out z.1,z.2)<0 → ∃u>z.1.2,∃K,h.route.Crossing u z.2 K)
theorem Root.signal (h:Root (a.F t) x) (v:a.Valid) (ht:t∈v.route.interval):
    ∀ᶠ z in 𝓝 ((a,t),x),Transfer z:=by
  let F:=fun (b:Sheet×ℝ) (s:ℝ)=>(b.1.F s,b.2)
  let H:=fun z:(Sheet×ℝ)×ℝ=>F z.1 z.2
  have hc:Continuous H:=(cont.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd
  have hr:∀ᶠ z in 𝓝 ((a,x),t),Ready (H z):=(hc.tendsto _).eventually (regular h.1 (a.mark _).1).2
  obtain ⟨A,hA,B,hB,hk⟩:=mem_nhds_prod_iff.mp hr
  obtain ⟨l,r,hli,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hB (Ioo_mem_nhds ht.1 ht.2))
  have hv:=rising_sign h.tipped h.2
  obtain ⟨s,hs,hs'⟩:=((show ∀ᶠ s in 𝓝[<] t,s∈Ioo l t from Ioo_mem_nhdsLT hli.1).and hv.2).exists
  obtain ⟨u,hu,hu'⟩:=((show ∀ᶠ u in 𝓝[>] t,u∈Ioo t r from Ioo_mem_nhdsGT hli.2).and hv.1).exists
  have hx:∀b∈A,∀y∈Icc s u,Ready (F b y):=fun b hb y hy=>
    hk (show (b,y)∈A ×ˢ B from ⟨hb,(hsub ⟨hs.1.trans_le hy.1,hy.2.trans_lt hu.2⟩).1⟩)
  have hs₀:0<s:=(hsub ⟨hs.1,hs.2.trans hli.2⟩).2.1
  have hu₀:u<a.cap:=(hsub ⟨hli.1.trans hu.1,hu.2⟩).2.2
  let m:=(a,x)
  have ha:m∈A:=mem_of_mem_nhds hA
  have he:s≤u:=(hs.2.trans hu.1).le
  have hd (y:ℝ) (hy:y∈Icc s u):ContinuousAt (fun b=>D (F b y)) m:=
    (regular (hx _ ha _ hy) (a.mark _).1).1.continuousAt.comp
      (f:=fun b=>H (b,y)) (hc.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hw:∀ᶠ b in 𝓝 m,b∈A ∧ D (F b s)<0 ∧ 0<D (F b u):=
    Eventually.and hA (((hd _ ⟨le_rfl,he⟩).eventually_lt_const hs').and ((hd _ ⟨he,le_rfl⟩).eventually_const_lt hu'))
  have ca:Continuous (fun z:Steps×ℝ=>(z.1.1,z.2)):=by fun_prop
  have cb:Continuous (fun z:Steps×ℝ=>z.1.2):=by fun_prop
  have cc:Continuous (fun z:Steps×ℝ=>z.1.1.cap):=by unfold Sheet.cap;fun_prop
  filter_upwards [(ca.tendsto ((a,t),x)).eventually hw,cb.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs.2 hu.1),
    (cc.tendsto ((a,t),x)).eventually_const_lt hu₀] with z hz ht' hu' h
  let b:=(z.1.1,z.2)
  let W:=fun y=>D (F b y)
  have he:∀y∈Icc s u,Ready (F b y):=hx _ hz.1
  have hd:ContinuousOn W (Icc s u):=fun y hy=>
    ((regular (he _ hy) (b.1.mark _).1).1.continuousAt.comp
      (f:=fun y=>H (b,y)) (hc.comp (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt
  have hit (y:ℝ) (hy:y∈Icc s u) (h₀:W y=0):∃K,h.route.Crossing y z.2 K:=
    Root.cross ⟨he _ hy,h₀⟩ h ⟨hs₀.trans_le hy.1,hy.2.trans_lt hu'⟩
  constructor
  · intro hw
    obtain ⟨y,hy,hy'⟩:=intermediate_value_Icc ht'.1.le (hd.mono (Icc_subset_Icc_right ht'.2.le)) ⟨hz.2.1.le,hw.le⟩
    exact ⟨y,hy.2.lt_of_ne (by rintro rfl;exact hw.ne' hy'),hit _ ⟨hy.1,hy.2.trans ht'.2.le⟩ hy'⟩
  intro hw
  obtain ⟨y,hy,hy'⟩:=intermediate_value_Icc ht'.2.le (hd.mono (Icc_subset_Icc_left ht'.1.le)) ⟨hw.le,hz.2.2.le⟩
  exact ⟨y,hy.1.lt_of_ne (by rintro rfl;exact hw.ne hy'),hit _ ⟨ht'.1.le.trans hy.1,hy.2⟩ hy'⟩
end Hit
end Chambers.Sct.Inlet
