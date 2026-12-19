import SkiesHollyFork261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}


open Holly (Span)
open Yew (scalar speed pole flow integral integralD factor regular poleD split boost linear Gauge Room)
open Cypress (Fails)
variable {v:Flight p} {s:ℝ} {b:ℝ→ℝ}

theorem sweep (hp:Span p) (hd:0<d) (he:0<e) (hs:0<s) (ht:s<t) (hn:p.A∉Icc s t)
    (hg:∀y,0<y→HasDerivAt b (flow v d e (b y) y) y) (hb:pole p s≤b s):pole p t<b t:=by
  let w:=fun y=>Real.exp (-integral s (factor v) y)
  let X:=fun y=>w y*(b y-pole p y)
  have hv(y)(hy:y∈Icc s t):HasDerivAt X (w y*(d+e*y+boost p y)) y:=by
    have hY:=hs.trans_le hy.1
    have hh:HasDerivAt w (w y*(-factor v y)) y:=(integralD hs hY (fun _ hz=>(regular (d:=d) (e:=e) v hz).1)).neg.exp
    apply (hh.fun_mul ((hg y hY).fun_sub (poleD (d:=d) (e:=e) v hY (fun e=>hn (e ▸ hy))))).congr_deriv
    rw [Yew.split v d e (b y) hY,Yew.split v d e (pole p y) hY];ring
  have ha:StrictMonoOn X (Icc s t):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy=>(hv y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy:=interior_subset hy
    rw [(hv y hy).deriv]
    have he₁:0<1-2*p.q:=by linarith only [hp.high]
    have he₂:=hp.pos;have he₃:=v.good.positive
    have hY:=hs.trans_le hy.1
    have he₄:y-p.A≠0:=sub_ne_zero.mpr (fun e=>hn (e ▸ hy))
    unfold w Yew.boost;positivity
  have hg:=ha (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  exact sub_pos.mp (pos_of_mul_pos_right (lt_of_le_of_lt (show 0≤X s from mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hb)) hg) (Real.exp_pos _).le)
theorem ramp (hp:Span p) (hd:0<d) (he:0<e) (hs:0<s) (_ht:s<p.A) (_hu:p.A<t)
    (hg:∀y,0<y→HasDerivAt b (flow v d e (b y) y) y) (hb:pole p s≤b s) (hT:b t≤pole p t)
    (hy:y∈Ioo s t):0<mass p (b y) y:=by
  have ha:=hs.trans hy.1
  refine mul_pos (div_pos (add_pos zero_lt_one ha) ha) (sub_pos.mpr ?_)
  rcases lt_trichotomy y p.A with h|rfl|h
  · have ho:=sweep hp hd he hs hy.1 (fun hx=>h.not_ge hx.2) hg hb
    rw [pole,div_lt_iff_of_neg (sub_neg.mpr h)] at ho
    linarith only [ho]
  · simpa using sq_pos_of_pos ha
  have ho:b y<pole p y:=lt_of_not_ge fun hx=>(sweep hp hd he ha hy.2 (fun hx=>h.not_ge hx.1) hg hx).not_ge hT
  rw [pole,lt_div_iff₀ (sub_pos.mpr h)] at ho
  linarith only [ho]
theorem gauge_or (v:Flight p) (_h:Regular m p D u) (hp:Span p) (hd:0<d) (he:0<e) (hn:¬Fails v m u d e)
    (hs:0<s) (hL:s<p.A) (hR:p.A<t) (hv:∀x∈Icc 0 (m.time u),(m.run u x).2∈Ioo s t):
    Nonempty (Gauge v d e s t):=by
  obtain ⟨b,hB,hD⟩:=Yew.launch v d e hs (Yew.pole p s)
  have hP:Yew.pole p t<b t:=by
    by_contra! hh
    exact hn ⟨b,hD,fun x hx=>ramp hp hd he hs hL hR hD hB.ge hh (hv x hx)⟩
  have h₀:b s<0:=hB.trans_lt (div_neg_of_pos_of_neg (sq_pos_of_pos hs) (sub_neg.mpr hL))
  have h₁:0<b t:=(div_pos (sq_pos_of_pos (hp.pos.trans hR)) (sub_pos.mpr hR)).trans hP
  obtain ⟨z,hZ,hG⟩:=linear s 0 (factor v) (fun y=>1+y) hs
    (fun y hy=>(Yew.regular (d:=d) (e:=e) v hy).1) (by intros;fun_prop)
  have hm:Continuous (fun a:ℝ=>b t-a*z t):=by fun_prop
  have hn:=hm.continuousAt.eventually_const_lt (show 0<b t-0*z t by simpa)
  obtain ⟨a,ha,hv⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),0<a from self_mem_nhdsWithin).and (hn.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨fun y=>b y-a*z y,a,ha,fun y hy=>?_,by simpa [hZ],hv⟩⟩
  apply ((hD _ hy).fun_sub ((hG _ hy).const_mul _)).congr_deriv
  rw [Yew.split v d e _ hy];ring

theorem space_or (v:Flight p) (h:Regular m p D u) (hp:Span p) (hd:0<d) (he:0<e) (hn:¬Fails v m u d e):Nonempty (Room v d e):=by
  obtain ⟨a,ha,b,hb,hg⟩:=Yew.gap v hd he
  let Y:=fun t=>(m.run u t).2
  have hY:ContinuousOn Y (Icc 0 (m.time u)):=fun t ht=>(h.solution ht).continuousAt.snd.continuousWithinAt
  have hne:(Icc 0 (m.time u)).Nonempty:=⟨0,le_rfl,h.period_pos.le⟩
  obtain ⟨l,hl,hL⟩:=isCompact_Icc.exists_isMinOn hne hY
  obtain ⟨r,_,hR⟩:=isCompact_Icc.exists_isMaxOn hne hY
  obtain ⟨s,hs,hs'⟩:=exists_between (lt_min (lt_min hb hp.pos) (h.upper l hl))
  obtain ⟨t,ht⟩:=exists_gt (max (max (1/b) p.A) (Y r))
  rw [lt_min_iff,lt_min_iff] at hs'
  rw [max_lt_iff,max_lt_iff] at ht
  obtain ⟨w⟩:=gauge_or v h hp hd he hn hs hs'.1.2 ht.1.2
    (fun _ hx=>⟨hs'.2.trans_le (hL hx),(hR hx).trans_lt ht.2⟩)
  refine ⟨⟨s,t,a,hs,hs'.1.2.trans ht.1.2,ha,w,fun y hy hn=>hg y hy ?_⟩⟩
  rw [mem_Ioo,not_and_or,not_lt,not_lt] at hn
  exact hn.imp (fun e=>e.trans_lt hs'.1.1) (fun e=>ht.1.1.trans_le e)


end Chambers.Skies.Median.Haven.Juniper