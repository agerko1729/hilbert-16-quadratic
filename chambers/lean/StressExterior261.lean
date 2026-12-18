import StressBare261
import StressSilver261
import StressFar261
/-! The inward path reaches the sector of simple
weak attractors. Combined with outward continuation
this covers every mixed one-cycle chamber. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable {P : Par} {f : Coeff}

theorem Box.rail_speed (h : Box P) (hd : P.d<0) (k : ℝ) :
    HasDerivAt (fun t=>rail k (line P (sail P) t)) (k-speed P) 0 := by
  apply (((vary_trace P (sail P)).const_mul k).sub
    (vary_first P (sail P) (h.root_pos (h.other_neg (.inl hd))).ne')).congr_deriv
  rw [h.accel hd,show (sail P).C=1 from rfl,mul_one]
theorem increased {V : Par→ℝ} {c v : ℝ} (h : mild false P) (hv : Continuous V) (hp : 0<V P)
    (hD : HasDerivAt (fun t=>V (line P (sail P) t)) v 0) (he : 0≤ -v+c*V P) :
    ∀ᶠt in 𝓝[>] (0:ℝ),∀ᶠQ in 𝓝 P,weight (-c-1) V P<weight (-c-1) V (walk false Q (sail P) t) := by
  apply better (continuous_weight _ hv) h (weighted hD rfl)
  simp only [sign,Bool.false_eq_true,↓reduceIte,neg_mul,one_mul,neg_pos]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith only [hp,he])

theorem advance_in (hP : state false f P) : Landed f := by
  by_contra hn
  have hp:=hP.1
  obtain ⟨k,r,hr,hk⟩:=hp.finite
  let D:=space r (bias P) ∩ {p:Par | p.d≤P.d}∩{p | rail k P≤rail k p}
  have hc : IsCompact D:=((compact hp.box.hot hp.box.top).inter_right
    (isClosed_le cont_trace continuous_const)).inter_right (isClosed_le continuous_const (rail_cont k))
  have hd (p) (h : p∈D) : Box p ∧ p.d<0:=⟨h.1.1.1,lt_of_le_of_lt h.1.2 hp.trace⟩
  obtain ⟨b,hb⟩:=aBound hc hd
  let A:=weight (-b-1) a
  let K:=D∩{p | A P≤A p}
  have hc' : IsCompact K:=hc.inter_right (isClosed_le continuous_const (continuous_weight _ cont_a))
  have he (p) (h : p∈K) : Box p ∧ p.d<0 ∧ 0<p.a := by
    have hi : 0<A p:=(mul_pos (Real.exp_pos _) hp.peg).trans_le h.2
    exact ⟨(hd _ h.1).1,(hd _ h.1).2,pos_of_mul_pos_right hi (Real.exp_pos _).le⟩
  obtain ⟨c,hc''⟩:=sBound hc' he
  let V:=weight (-c-1) silver
  let S:=K∩{p | state false f p}
  have h₀ : P∈S:=⟨⟨⟨⟨⟨hp.box,hr P hp rfl le_rfl,rfl⟩,le_refl P.d⟩,le_refl (rail k P)⟩,le_refl (A P)⟩,hP⟩
  have hs : closure S⊆K:=closure_minimal inter_subset_left hc'.isClosed
  have hv : Continuous V:=continuous_weight _ sCont
  obtain ⟨p,hp',hmax⟩:=(hc'.of_isClosed_subset isClosed_closure hs).exists_isMaxOn
    ⟨P,subset_closure h₀⟩ hv.continuousOn
  have hq:=hs hp'
  obtain ⟨hx,ht,ha⟩:=he _ hq
  have hV : 0<V p:=(mul_pos (Real.exp_pos _) (sPos hp)).trans_le (hmax (subset_closure h₀))
  have hw : 0<silver p:=pos_of_mul_pos_right hV (Real.exp_pos _).le
  have hh:=hx.valid_in ha ht hw
  have hdir:=hx.inner ht ha (sub_pos.mpr hh.1.definite)
  have hspeed:=hk p hx hq.1.1.2 hq.1.1.1.2.2 hq.1.2 ha
  have hrail:=better (rail_cont k) hh (hx.rail_speed ht k) (by simpa [sign] using hspeed)
  have hA:=increased hh cont_a ha (vary_a ..) (hb p hq.1)
  have hV':=increased hh sCont hw sChange (hc'' p hq)
  have hu:=extend (f:=f) hh hdir
  obtain ⟨t,ht,hu,hA,hV',hR⟩:=(eventually_mem_nhdsWithin.and (hu.and (hA.and (hV'.and hrail)))).exists
  obtain ⟨q,hq',hu,hA,hV',hR⟩:=((mem_closure_iff_frequently.mp hp').and_eventually (hu.and (hA.and (hV'.and hR)))).exists
  let R:=walk false q (sail p) t
  obtain ⟨hg,hg',hj⟩:=hu hq'.2
  have hr' : state false f R:=retained hn hg hg' hj
  have h₁ : bias R=bias P:=by unfold R walk;rw [fixed];exact hq'.1.1.1.1.2.2
  have h₂ : R.d≤P.d := by
    unfold R walk;rw [trace,show (sail p).C=1 from rfl]
    simpa [sign] using le_trans (sub_le_self q.d (show 0≤t from ht.le)) hq'.1.1.1.2
  have h₃ : rail k P≤rail k R:=le_trans hq.1.2 hR.le
  have h₄ : A P≤A R:=le_trans hq.2 hA.le
  have hf : R∈S:=⟨⟨⟨⟨⟨hr'.1.box,hr R hr'.1 h₁ h₃,h₁⟩,h₂⟩,h₃⟩,h₄⟩,hr'⟩
  exact hV'.not_ge (hmax (subset_closure hf))
end Chambers.Fence.Crowd.Stress
namespace Chambers.Fence.Crowd
theorem exterior_landed (f : Coeff) (h : Exterior f) : Landed f := by
  obtain ⟨P,hP,hh,_,hf⟩:=h
  exact Stress.advance_in (P:=twin P) ⟨Stress.quarter_panel hP,hh,hf⟩

theorem mixed_single {x y : SecWeak.Row}
    (hx : profile x=(1,1,2,1)) (hy : profile y=(1,1,2,1))
    (h : Chambers.Affine.sizes x 0=(1,1)) (k : Chambers.Affine.sizes y 0=(1,1)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y :=
  single_conditional exterior_landed bare_landed hx hy h k
end Chambers.Fence.Crowd
