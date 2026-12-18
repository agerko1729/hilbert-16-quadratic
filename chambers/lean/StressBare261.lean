import StressBronze261
/-! A maximizing sequence in a single chamber cannot
stop on a candidate separatrix loop. Propagate the
approximating points by a common small step. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable {P : Par} {s : Diff} {b : Bool} {f : Coeff}

theorem finish_out (h : mild true P) (hd : 0≤P.d) (hf : Hopf.approaches f (twin P).W) : Landed f := by
  let Q:=twin P
  have hr : 0<Q.r:=neg_pos.mpr h.2.1
  have ht : Q.d≤0:=by rw [twin_d];exact neg_nonpos.mpr hd
  have ha : 0<landing Q:=(twin_seat P).symm ▸ h.2.2.1
  let F:=fun t=>make (Q.x-t) Q.u Q.r Q.a
  have hc : Continuous F:=by unfold F make;fun_prop
  have he : F 0=Q:=by simp [F,make_self]
  have hu : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 Q) := by rw [←he];exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,h₁,w,h₂,hf⟩:=(eventually_mem_nhdsWithin.and (hu.eventually (h.1.twin.near.and
    ((cont_seat.continuousAt.eventually_const_lt ha).and ((contW.tendsto Q).eventually hf.near))))).exists
  have hp : (F t).d<0:=by change Q.x-t+Q.r<0;unfold d at ht;linarith only [ht,show 0<t from h₁]
  exact w.from_right hr hp h₂.le hf
theorem finish_in (h : mild false P) (hd : P.first≤0) (hf : Hopf.approaches f P.W) : Landed f := by
  let F:=make P.x P.u P.r
  have hc : Continuous F:=by unfold F make;fun_prop
  have he : F P.a=P:=make_self P
  have hu : Tendsto F (𝓝[>] P.a) (𝓝 P) := by
    have hj:=hc.tendsto P.a;rw [he] at hj;exact hj.mono_left nhdsWithin_le_nhds
  obtain ⟨t,h₁,h₂,hf⟩:=(eventually_mem_nhdsWithin.and (hu.eventually (h.near.and ((contW.tendsto P).eventually hf.near)))).exists
  have hj : Edge.den P.x P.u P.r<0 := by
    have hr : P.d<0:=h.2.2.2.2
    unfold Edge.den d at *
    linarith only [hr,mul_neg_of_pos_of_neg h.1.up h.2.1]
  have hs : (F t).first<0 := by
    rw [first_formula,Edge.linear] at hd
    rw [first_formula,show (F t).a=t from make_a ..]
    change coef P.x P.u P.r t<0
    rw [Edge.linear];linarith only [hd,mul_lt_mul_of_neg_left (show P.a<t from h₁) hj]
  exact (show Bench.Thread (F t) from ⟨h₂.1,h₂.2.1.le,h₂.2.2.2.2,h₂.2.2.1,hs,h₂.2.2.2.1⟩).joins hf
theorem retained (hn : ¬Landed f) (h : mild b P) (hh : keeps b P) (hf : Hopf.approaches f (point b P).W) :
    state b f P := by
  refine ⟨?_,hh,hf⟩
  cases b
  · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2,lt_of_not_ge (fun he=>hn (finish_in h he hf))⟩
  exact ⟨h.1,h.2.1,h.2.2.1,lt_of_not_ge (fun he=>hn (finish_out h he hf)),h.2.2.2.2⟩
theorem stronger {V : Par→ℝ} (hv : Continuous V) (h : mild b P)
    (hg : ∀ᶠt in 𝓝[>] (0:ℝ),V P<V (walk b P s t)) :
    ∀ᶠt in 𝓝[>] (0:ℝ),∀ᶠQ in 𝓝 P,V P<V (walk b Q s t) := by
  filter_upwards [hg] with t ht
  have he : ContinuousAt (fun Q:Par=>walk b Q s t) P :=
    (walk_cont h.root.ne').comp (f:=fun Q:Par=>(Q,t)) (continuousAt_id.prodMk continuousAt_const)
  exact (hv.continuousAt.comp he).eventually_const_lt ht
theorem better {V : Par→ℝ} {v : ℝ} (hv : Continuous V) (h : mild b P)
    (he : HasDerivAt (fun t=>V (line P s t)) v 0) (hg : 0<sign b*v) :
    ∀ᶠt in 𝓝[>] (0:ℝ),∀ᶠQ in 𝓝 P,V P<V (walk b Q s t) := by
  apply stronger hv h
  cases b
  · simpa [walk,sign,start] using down_if he (by simpa [sign] using hg)
  simpa [walk,sign,start] using up_if he (by simpa [sign] using hg)

theorem advance_out (hP : state true f P) : Landed f := by
  by_contra hn
  let K:=space P.d (bias P) ∩ {p:Par | P.first≤p.first}
  let S:=K ∩ {p | state true f p}
  have hQ:=hP.1.box
  have hK : IsCompact K:=(compact hQ.hot hQ.top).inter_right (isClosed_le continuous_const cont_first)
  have h₀ : P∈S:=⟨⟨⟨hQ,le_rfl,rfl⟩,le_refl P.first⟩,hP⟩
  have hk : closure S⊆K:=closure_minimal inter_subset_left hK.isClosed
  have hj : ∀q∈K,Box q ∧ 0<q.first:=fun _ h=>⟨h.1.1,hP.1.first.trans_le h.2⟩
  obtain ⟨c,hc⟩:=bBound hK hj
  let V:=weight (c+1) bronze
  have hv : Continuous V:=continuous_weight _ bCont
  obtain ⟨p,hp,hmax⟩:=(hK.of_isClosed_subset isClosed_closure hk).exists_isMaxOn
    ⟨P,subset_closure h₀⟩ hv.continuousOn
  obtain ⟨hx,hf⟩:=hj _ (hk hp)
  have hm : 0<V p:=(mul_pos (Real.exp_pos _) (bPos hP.1.toLobe)).trans_le (hmax (subset_closure h₀))
  have hw : 0<bronze p:=pos_of_mul_pos_right hm (Real.exp_pos _).le
  have w:=hx.valid hw
  have hr:=hx.other_neg (.inr hf)
  have hz : ∃ᶠ q in 𝓝 p,q∈S:=mem_closure_iff_frequently.mp hp
  rcases hx.seat.eq_or_lt with ha|ha
  · exact hn (axis_end w hr ha.symm hf (hz.mono (fun _ h=>h.2.2.2)))
  have hh : mild true p:=⟨w,hr,ha,hx.lit w,hf⟩
  obtain ⟨s,hs,hc',hs₁,hs₂⟩:=bStrict hx hf hw (hc _ (hk hp))
  have hj:=better hv hh (weighted (c:=c+1) bChange hc') (by simpa [sign] using (mul_pos (Real.exp_pos _) hs₂))
  have hl:=better cont_first hh (vary_first p s hh.root.ne') (by simpa [sign] using hs₁)
  obtain ⟨t,ht,he,hu,hf'⟩:=(eventually_mem_nhdsWithin.and ((extend (f:=f) hh hs).and (hj.and hl))).exists
  obtain ⟨q,hq,he,hu,hf'⟩:=(hz.and_eventually (he.and (hu.and hf'))).exists
  let R:=walk true q s t
  obtain ⟨hg,hg',hj⟩:=he hq.2
  have hr' : state true f R:=retained hn hg hg' hj
  have hv₁ : P.d≤R.d:=by
    unfold R walk;rw [trace,hc'];simp only [sign,↓reduceIte,one_mul,mul_one]
    exact hq.1.1.2.1.trans (le_add_of_nonneg_right ht.le)
  have hv₂ : bias R=bias P:=by unfold R walk;rw [fixed];exact hq.1.1.2.2
  have hh' : R∈S:=⟨⟨⟨hr'.1.box,hv₁,hv₂⟩,le_trans (hk hp).2 hf'.le⟩,hr'⟩
  exact hu.not_ge (hmax (subset_closure hh'))
end Chambers.Fence.Crowd.Stress
namespace Chambers.Fence.Crowd
theorem bare_landed (f : Coeff) (h : Bare f) : Landed f := by
  obtain ⟨P,hP,hc,hf⟩:=h
  apply Stress.advance_out (P:=twin P)
  exact ⟨Stress.quarter_panel hP,Stress.twin_clean hc,by simpa [Stress.point,twin_twice] using hf⟩
end Chambers.Fence.Crowd
