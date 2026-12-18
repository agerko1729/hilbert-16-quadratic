import SctGlidePush261

/-! The upper tangent remains a barrier for
    outward detunings. It forces a transported
    orbit through the interior of a limiting loop. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {x : Plane} {V : Plane→Plane} {K S : Set Plane} {d c : ℝ}

theorem pointsTo.biased {u : Plane} (h : pointsTo P u c) (hd : 0<d) (hc : 0<c)
    (hk : Guard (bias P.W d) K) : ∀ p∈closure (inner K),0<Dulac.V u p := by
  obtain ⟨v,hv,he⟩:=Dulac.Certificate.perp u
  apply hk.divisor (Dulac.V u) ((smoothV u).differentiable one_ne_zero) hc.ne' _ hv
  · intro t _
    have hz : Angle.along u (t • v)=0 := by simp [Angle.along] at *;linear_combination t*he
    simp [Dulac.V,hz]
  intro p hp
  have hh:=(h p (fun he=>by simp [he,Dulac.V,Angle.along] at hp))
  have ht : Angle.along u p= -1:=by unfold Dulac.V at hp;linarith only [hp]
  rw [derivV,bias_vel,show Angle.along u (vel P.W p+d • p)=
    Angle.along u (vel P.W p)+d*Angle.along u p by simp [Angle.along];ring,
    residual,hp,mul_zero,zero_add,ht]
  linarith only [hh,mul_pos hc hd]

theorem slant (hg : FieldGap P) (hd : 0<d) (hk : Guard (bias P.W d) K)
    (hp : x∈rim K) : x.1-hi P*x.2≤1 := by
  obtain ⟨_,hb,_,hc,_⟩:=colors hg.1
  have he : Continuous (fun μ : ℝ=>Dulac.V (-μ,hi P) x) := by unfold Dulac.V Angle.along;fun_prop
  have hh : 0≤Dulac.V (-(1:ℝ),hi P) x := ge_of_tendsto ((he.tendsto 1).mono_left nhdsWithin_le_nhds)
    ((hb.slanted hg).mono fun _ hh=>(hh.biased hd hc hk x (Guard.rim_closure hp)).le)
  unfold Dulac.V Angle.along at hh;linarith only [hh]

def reachesAxis (P : Base) (V : Plane→Plane) (K : Set Plane) (q : Pulse) (x : Plane) :=
  0<q.1.2 → 0<x.1 → x.1-hi (fresh P q)*x.2≤1 →
  liftMap V q.1.2 x∉inner K →
    (x.2=x.1 → 0<(liftMap V q.1.2 x).2) ∧
    (x.2= -x.1 → (liftMap V q.1.2 x).2<0) ∧ (liftMap V q.1.2 x).2≠0

theorem Cover.axis (h : Cover V S) (hg : Guard P.W K) (hk : (1,0)∈rim K)
    (hv : vertical P (V (1,0))) (x : Plane) :
    ∀ᶠ z : Pulse×Plane in 𝓝 (stage E,x), reachesAxis P V K z.1 z.2 := by
  let L:=fun z:Pulse×Plane=>liftMap V z.1.1.2 z.2
  let F:=fun z:Pulse×Plane=>hi (fresh P z.1)
  let w:=(stage E,x)
  have he : L w=x:=by simp [L,w,stage,liftMap]
  have hf : F w=hi P:=by simp [F,w,stage,fresh]
  have hL : Continuous L:=cont_lift h
  have hF : Continuous F:=by have:=cont_hi;unfold F fresh;fun_prop
  have hu : Continuous (fun z : Pulse×Plane=>z.2.1-F z*z.2.2):=by fun_prop
  rcases lt_trichotomy x.2 0 with hy|hy|hy
  · have hh : (L w).2<0:=by rw [he];exact hy
    filter_upwards [hL.snd.continuousAt.eventually_lt_const hh,
      continuous_snd.snd.continuousAt.eventually_lt_const (show w.2.2<0 from hy)]
      with z hz hy _ ht _ _
    exact ⟨fun e=>(hy.not_ge (e.symm ▸ ht.le)).elim,fun _=>hz,hz.ne⟩
  swap
  · have hh : 0<(L w).2:=by rw [he];exact hy
    filter_upwards [hL.snd.continuousAt.eventually_const_lt hh,
      continuous_snd.snd.continuousAt.eventually_const_lt (show 0<w.2.2 from hy)]
      with z hz hy _ ht _ _
    exact ⟨fun _=>hz,fun e=>(hy.not_ge (e.symm ▸ (neg_nonpos.mpr ht.le))).elim,hz.ne'⟩
  rcases lt_or_ge x.1 0 with hh|hh
  · filter_upwards [continuous_snd.fst.continuousAt.eventually_lt_const (show w.2.1<0 from hh)]
      with z hz _ ht;exact (ht.not_ge hz.le).elim
  rcases lt_trichotomy x.1 1 with hx|hx|hx
  · have hr : L w∈inner K:=by
      rw [he,show x=x.1 • ((1,0):Plane) by ext <;> simp [hy]]
      exact rim_inner hk ⟨hh,hx⟩
    filter_upwards [(hL.tendsto w).eventually ((inner_open hg.finiteSize.isClosed).eventually_mem hr)]
      with z hz _ _ _ ht;exact (ht hz).elim
  swap
  · have hb : 1<w.2.1-F w*w.2.2:=by simpa [w,hy] using hx
    filter_upwards [hu.continuousAt.eventually_const_lt hb] with z hz _ _ ht
    exact (hz.not_ge ht).elim
  have hx' : x=(1,0):=Prod.ext hx hy
  have h₁ : (V w.2).1<F w*(V w.2).2:=by rw [hf];change (V x).1<hi P*(V x).2;rw [hx'];exact hv.2.2
  have hc : Continuous (fun z : Pulse×Plane=>(V z.2).1-F z*(V z.2).2) := by have:=h.cont;fun_prop
  have hh : 0<(L w).1:=by rw [he,hx];norm_num
  have hm : |w.2.2|<w.2.1:=by simp [w,hx,hy]
  have ht : Continuous (fun z : Pulse×Plane=>|z.2.2|-z.2.1):=by fun_prop
  filter_upwards [hc.continuousAt.eventually_lt_const (sub_neg.mpr h₁),
    hL.fst.continuousAt.eventually_const_lt hh,ht.continuousAt.eventually_lt_const (sub_neg.mpr hm)]
    with z hc hh hm hq _ hp hn
  have hy:=abs_lt.mp (sub_neg.mp hm)
  refine ⟨fun he=>(hy.2.ne he).elim,fun he=>(hy.1.ne' he).elim,fun he=>?_⟩
  change (L z).2=0 at he
  have ht : (L z).1<1:=by
    change z.2.1-F z*z.2.2≤1 at hp
    have he':=congrArg (fun y=>F z*y) he
    simp only [L,liftMap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he' ⊢
    linarith only [hp,mul_neg_of_pos_of_neg hq hc,he']
  apply hn
  change L z∈inner K
  rw [show L z=(L z).1 • ((1,0):Plane) by ext <;> simp [he]]
  exact rim_inner hk ⟨hh.le,ht⟩
end Chambers.Sct.Cut
