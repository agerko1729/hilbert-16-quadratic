import SkiesWaveLocal261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
variable {p C D R s z u:ℝ} {x:Box} {q:Plane} {G K:Set Plane} {f:Coeff}
def tension (x:Box):=c x+b x+a x+1
theorem near_ridge (hc:0<C) (hx:Range p x):
    ∃D R,0<D ∧ D<b x ∧ ∀ᶠ u:Box×ℝ in 𝓝 (x,0),Base p u.1 ∧ D<b u.1 ∧ (b u.1+1)*tension u.1≤R ∧
      ∀G,Orb p C u.1 u.2 G→∀q,q+mark C∈G→Ridge C u.1 D q:=by
  have h:=hx.toBase
  have hz:knot C x=(data p C x).s:=(at_knot p C x 0).symm.trans (by rw [zeroF hc h])
  obtain ⟨r,hr,hV⟩:=localize (q:=(b x,0)) (S:=univ) hc hx (add_pos zero_lt_one h.gap)
    (mark_knot hc h) (by rw [hz];exact Pole.saddle_zero (h.roots hc)) univ_mem
  let M:=tension x+1
  have hp:0<M:=by unfold M tension;linarith only [h.cp,h.ap,h.gap]
  obtain ⟨e,he,hh⟩:=exists_between (lt_min hr (lt_min h.gap (div_pos hr (mul_pos (by norm_num:0<(2:ℝ)) hp))))
  obtain ⟨he',he''⟩:=lt_min_iff.mp hh
  obtain ⟨heB,heU⟩:=lt_min_iff.mp he''
  have hR:2*e*M<r:=by rw [lt_div_iff₀ (by positivity:0<2*M)] at heU;linarith only [heU]
  let D:=b x-e
  let R:=(b x+e+1)*M
  have hd:0<D:=sub_pos.mpr heB
  have hd':D<b x:=sub_lt_self _ he
  refine ⟨D,R,hd,hd',?_⟩
  have hb:Continuous b:=by unfold b;fun_prop
  have ht:Continuous tension:=by unfold tension b c a;fun_prop
  have ht':tension x<M:=lt_add_one _
  have hf:Tendsto Prod.fst (𝓝 (x,(0:ℝ))) (𝓝 x):=continuousAt_fst.tendsto
  filter_upwards [hV,hf.eventually (near_base h),hf.eventually (hb.continuousAt.eventually_const_lt hd'),
    hf.eventually (hb.continuousAt.eventually_lt_const (lt_add_of_pos_right (b x) he)),
    hf.eventually (ht.continuousAt.eventually_lt_const ht')] with u hu hy h₁ h₂ h₃
  have hM:0<tension u.1:=by unfold tension;linarith only [hy.gap,hy.cp,hy.ap]
  have hqR:(b u.1+1)*tension u.1≤R:=mul_le_mul (by linarith only [h₂]) h₃.le hM.le (by linarith only [h.gap,he])
  refine ⟨hy,h₁,hqR,?_⟩
  intro G hG q hq
  have hk:=on_rails hc hy hG hq
  apply hk.smaller hy.gap
  by_contra! ha
  have hX:=hk.within hy.gap
  change b x-e≤Z C q at ha
  have hY:|speed C q|<r:=by
    calc
      _≤(b u.1-Z C q)*tension u.1:=hk.small hc hy.gap hy le_rfl
      _≤2*e*M:=mul_le_mul (by linarith only [ha,h₂]) h₃.le hM.le (by positivity)
      _<r:=hR
  have hZ:ZU C q∈Metric.ball (b x,0) r:=by
    rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
    change |Z C q-b x|<r ∧ |speed C q-0|<r
    exact ⟨abs_lt.mpr ⟨by linarith only [ha,he'],by linarith only [hX,h₂,he']⟩,by rwa [sub_zero]⟩
  have hh:=hu _ hZ G hG (show xy C (Z C q) (speed C q)+mark C∈G by rwa [decode hc (hk.positive hy.gap)])
  rw [hz] at hh
  exact (dead (h.roots hc)).not_gt hh.1
theorem near_gap (hc:0<C) (hx:Range p x) {S:Set Plane} (hs:S∈𝓝 (mark C)):
    ∃ρ>0,∀ᶠ u:Box×ℝ in 𝓝 (x,0),∀G,Orb p C u.1 u.2 G→¬G⊆S→∀q,q+mark C∈G→ρ≤‖ZU C q‖:=by
  have hz:vel (data p C x).f (mark C)=0:=by
    have hv:=(hx.toBase.roots hc).zn.2.1
    rw [Data.zenith] at hv;exact hv
  obtain ⟨ρ,hr,h₁⟩:=localize (q:=0) hc hx (by norm_num) (by simpa using decode_zero C) hz hs
  refine ⟨ρ,hr,?_⟩
  filter_upwards [h₁,continuousAt_fst.tendsto.eventually (near_base hx.toBase)] with u hu hy G hG hn q hq
  by_contra! ht
  have hv:ZU C q∈Metric.ball 0 ρ:=by simpa only [Metric.mem_ball,dist_zero_right] using ht
  exact hn (hu _ hv _ hG (show xy C (Z C q) (speed C q)+mark C∈G by
    rwa [decode hc ((on_rails hc hy hG hq).positive hy.gap)])).2
end Chambers.Skies.Median.Coast.Wave