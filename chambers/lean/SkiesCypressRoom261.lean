import SkiesYewPressure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Cypress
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

open Yew (factor flow debt pole launch linear regular gauge ramp gap split Room Gauge)
def Fails (v:Flight p) (m:Maps) (u:Point) (d e:ℝ):=∃b:ℝ→ℝ,
  (∀y,0<y→HasDerivAt b (Yew.flow v d e (b y) y) y)∧
  ∀t∈Icc 0 (m.time u),0<mass p (b (m.run u t).2) (m.run u t).2
variable {s:ℝ}
theorem gauge_or (v:Flight p) (_h:Regular m p D u) (hp:Area p) (hd:0<d) (he:0<e) (hn:¬Fails v m u d e)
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

theorem space_or (v:Flight p) (h:Regular m p D u) (hp:Area p) (hd:0<d) (he:0<e) (hn:¬Fails v m u d e):Nonempty (Room v d e):=by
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

end Chambers.Skies.Median.Haven.Cypress