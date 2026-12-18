import WallEnergy261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
def Track.live (p:Params):=Track p ∧ |p.k| < |p.v| ∧ p.num<0
variable {p:Params} {f:Coeff} {z:ℝ}
theorem cnum:Continuous num:=by unfold num H i k v b;fun_prop
theorem live_near (h:Track.live p):∀ᶠ q in 𝓝 p,Track.live q:=by
  have hk:Continuous k:=continuous_fst
  have hv:Continuous v:=continuous_snd.fst
  have hb:Continuous b:=continuous_snd.snd
  have hj:Continuous j:=by unfold j;fun_prop
  have ht:Continuous (fun p:Params=>p.k*(2*p.i-p.v-p.b)):=by unfold i;fun_prop
  filter_upwards [h.1.toCore.toSeed.near,hv.abs.continuousAt.eventually_lt hb.continuousAt h.1.width,
    hk.abs.continuousAt.eventually_lt hv.abs.continuousAt h.2.1,hj.continuousAt.eventually_const_lt h.1.other,
    ht.continuousAt.eventually_const_lt h.1.trace,cnum.continuousAt.eventually_lt_const h.2.2]
      with q ha hb hc hd he hf
  exact ⟨⟨⟨ha,hb,hd⟩,hc.le,he,hf.le⟩,hc,hf⟩
def sliceAt (p:Params) (t:ℝ):Params:=(p.k,p.v,(1-t)*p.b-t)
theorem at0 (p:Params):p.sliceAt 0=p:=by simp [sliceAt,k,v,b]
theorem segment (p:Params) (t:ℝ):(p.sliceAt t).energy=(1-t)*p.energy+t*(p.v-p.k)*(p.k+p.v)^3/12:=by
  simp only [energy,val,M,N,det0,B,i,j,k,v,b,sliceAt];ring
theorem frequent (h:Track.live p):∃ᶠ q in 𝓝 p,q.energy≠0:=by
  by_cases he:p.energy=0
  swap
  · exact fun hn=>hn.self_of_nhds he
  have hc:Continuous p.sliceAt:=by unfold sliceAt;fun_prop
  have ht:Tendsto p.sliceAt (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa only [at0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have ha:p.v-p.k≠0:=by intro e;have hb:=h.2.1;rw [sub_eq_zero.mp e] at hb;exact lt_irrefl _ hb
  have hb:p.k+p.v≠0:=by intro e;have hd:=h.2.1;rw [eq_neg_of_add_eq_zero_left e,abs_neg] at hd;exact lt_irrefl _ hd
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [segment,he,mul_zero,zero_add]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (show 0<t from ht).ne' ha) (pow_ne_zero _ hb)) (by norm_num)
theorem polish (h:Track p) (he:Edge f (p.point z)) (hs:p.num<0):
    ∃q:Params,Track.live q ∧ Edge f (q.point z) ∧ q.energy≠0:=by
  have hv:Track.live p:=⟨h,h.toCore.ordered (h.stop he),hs⟩
  have ht:Tendsto p.path (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa only [path₀] using (p.pathc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,h₁,h₂⟩:=((h.sweep he hs).and (ht.eventually (live_near hv))).exists
  obtain ⟨q,hh,hk,hp⟩:=((frequent h₂).and_eventually ((live_near h₂).and h₁)).exists
  exact ⟨q,hk,hp,hh⟩
end Chambers.Sct.Hold.Wall.Params