import SkiesWaveApron261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
variable {p C D R ρ s z u:ℝ} {x:Box} {q:Plane} {G K:Set Plane} {f:Coeff}
theorem ridge0 (hc:0<C) (hx:Base p x) (hd:0<D):Ridge C x D 0:=by
  obtain ⟨ha,hb,hh⟩:0<a x∧0<b x∧0<c x:=⟨hx.ap,hx.gap,hx.cp⟩
  constructor
  · simpa using hd
  · simp only [rail,Prod.fst_zero,Prod.snd_zero,zero_sub,mul_zero,sub_zero,mul_neg,neg_neg]
    positivity
  simp only [rail,Prod.fst_zero,Prod.snd_zero,zero_sub,mul_zero,sub_zero,neg_lt_zero]
  positivity
theorem ridge_back (h:Ridge C x D (s • q)) (hh:Ridge C x D 0) (hs:1<s):Ridge C x D q:=by
  have hu:0<s:=zero_lt_one.trans hs
  have he (i:ℝ):s*rail C (b x) i q=rail C (b x) i (s • q)+(s-1)*rail C (b x) i 0:=by
    unfold rail;dsimp;ring
  refine ⟨?_,?_,?_⟩
  · have hm:1<(1+D)*(1+C*(s*q.2)):=h.up
    have hn:1<(1+D)*(1+C*0):=hh.up
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [hm,mul_lt_mul_of_pos_left hn (sub_pos.mpr hs)]
  · apply pos_of_mul_pos_right _ hu.le
    rw [he];exact add_pos h.low (mul_pos (sub_pos.mpr hs) hh.low)
  apply neg_of_mul_neg_right _ hu.le
  rw [he];exact add_neg h.high (mul_neg_of_pos_of_neg (sub_pos.mpr hs) hh.high)
theorem inside (hg:Guard f K) (h:∀q∈K,Ridge C x D q) (ht:Ridge C x D 0) (hq:q∈closure (inner K)):Ridge C x D q:=by
  rcases hg.closure_cases hq with hq|hq
  swap;exact h _ hq.1
  by_cases hn:q=0
  · rw [hn];exact ht
  obtain ⟨r,hr,he⟩:=hg.point hn
  exact ridge_back (h _ he.1) ht (lt_of_not_ge fun s=>hq r ⟨hr.le,s⟩ he.1)
theorem portrait (hc:0<C) (hx:Base p x) (hd:0<D) (hv:D≤b x) (hR:(b x+1)*tension x≤R)
    (hG:Orb p C x s G) (h:∀q,q+mark C∈G→Ridge C x D q) (hr:∀q,q+mark C∈G→ρ≤‖ZU C q‖):
    ∃K,Canvas C D R ρ (g p C x s) K:=by
  let w:=F p C x s
  have hh:=hx.ready hc s
  have hG:Binest.Circle w.f w.q G:=by rw [at_mark];exact hG
  have ht:Turns w:=by simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hG.focus
  let K:=place Id2 (-w.q) '' G
  have hk:=hG.push (move hh)
  rw [act_id,add_neg_cancel] at hk
  have hg:Guard (g p C x s) K:=periodic_guard (core_rotor hh ht) (hh.marked.2.1.2.trans_eq (track hh).2.symm) hk.orbit hk.around
  have he:∀q∈K,q+mark C∈G:=by
    rintro _ ⟨q,hq,rfl⟩
    rw [←at_mark p C x s]
    simpa [place,act_id,add_assoc,w] using hq
  refine ⟨K,hg,?_,?_,fun q hq=>hr _ (he q hq.1)⟩
  · obtain ⟨z,T,hz,he⟩:=Lift.of_periodic hk.orbit
    change range z=Lift.up '' K at he
    rw [←lift_eq he]
    rintro q ⟨⟨t,rfl⟩,_⟩
    exact hz.toTrajectory.affine_moving (hz.interior t).ne'
  intro q hq
  have hu:=inside hg (fun q hq=>h _ (he q hq)) (ridge0 hc hx hd) hq
  have hn:0≤tension x:=by unfold tension;linarith only [hx.gap,hx.cp,hx.ap]
  refine ⟨hu.positive hd,(hu.within hd).le,(hu.small hc hd hx hv).trans (?_ : (b x-Z C q)*tension x≤R)⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [xpos (hu.positive hd)]) hn).trans hR
theorem canvas (hc:0<C) (hx:Range p x) {S:Set Plane} (hs:S∈𝓝 (mark C)):
    ∃D R ρ,0<D ∧ D<b x ∧ 0<ρ ∧ ∀ᶠu:Box×ℝ in 𝓝 (x,0),∀G,Orb p C u.1 u.2 G→¬G⊆S→
      ∃K,Canvas C D R ρ (g p C u.1 u.2) K:=by
  obtain ⟨D,R,hd,hb,hh⟩:=near_ridge hc hx
  obtain ⟨r,hr,he⟩:=near_gap hc hx hs
  refine ⟨D,R,r,hd,hb,hr,?_⟩
  filter_upwards [hh,he] with u h hr G hG hn
  exact portrait hc h.1 hd h.2.1.le h.2.2.1 hG (h.2.2.2 G hG) (hr G hG hn)
end Chambers.Skies.Median.Coast.Wave