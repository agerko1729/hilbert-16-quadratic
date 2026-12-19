import SkiesYewGauge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Yew
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {A B y:ℝ}

variable {s t d e:ℝ} {b:ℝ→ℝ} {v:Flight p}
theorem floor_speed (v:Flight p):∃a>0,∀y,0<y→a*(1+y)^2≤speed v y:=by
  have he:Continuous (Flight.rateQ p):=by unfold Flight.rateQ;fun_prop
  obtain ⟨z,hz,hh⟩:=v.swept_compact.exists_isMinOn ⟨_,v.sheet_mem zero_lt_one⟩ he.continuousOn
  refine ⟨_,v.rate_pos hz,fun y hy=>?_⟩
  have hv:=hh (v.sheet_mem hy)
  change Flight.rateQ p z≤Flight.rateQ p (v.sheet y) at hv
  rw [v.rate_eq hy] at hv
  exact (le_div_iff₀ (by positivity)).mp hv
theorem gap (v:Flight p) (hd:0<d) (he:0<e):∃a>0,∃b>0,∀y,0<y→y<b ∨ 1/b<y→a*(1+y)<debt v d e y:=by
  obtain ⟨r,hr,hR⟩:=floor_speed v
  let a:=min d e/2
  have ha:0<a:=half_pos (lt_min hd he)
  have hb:0<r*a:=mul_pos hr ha
  refine ⟨a,ha,r*a,hb,fun y hy hh=>?_⟩
  have hq:0<speed v y:=v.run_pos hy
  have hg:y<a*speed v y:=by
    have hR:=mul_le_mul_of_nonneg_left (hR y hy) ha.le
    rcases hh with h|h
    · linarith only [h,hR,mul_pos hb hy,mul_pos hb (sq_pos_of_pos hy)]
    linarith only [hb,hR,mul_pos hb hy,mul_lt_mul_of_pos_right ((div_lt_iff₀ hb).mp h) hy]
  have he₁:y*(1+y)/speed v y<a*(1+y):=(div_lt_iff₀ hq).mpr (by linarith only [mul_lt_mul_of_pos_right hg (add_pos zero_lt_one hy)])
  unfold debt;unfold a at *
  linarith only [he₁,min_le_left d e,mul_le_mul_of_nonneg_right (min_le_right d e) hy.le]

structure Room (v:Flight p) (d e:ℝ) where
  s:ℝ
  t:ℝ
  r:ℝ
  pos:0<s
  far:s<t
  lift:0<r
  line:Gauge v d e s t
  side:∀y,0<y→y∉Ioo s t → r*(1+y)<debt v d e y
theorem space (v:Flight p) (h:Regular m p D u) (hp:Area p) (hk:0<κ p)
    (hu:u.2=base p) (hz:D u=0) (hr:col D rad u=0)
    (hd:0<d) (he:0<e) (hc:col D (pull p d e) u≤0):Nonempty (Room v d e):=by
  obtain ⟨a,ha,b,hb,hg⟩:=gap v hd he
  let Y:=fun t=>(m.run u t).2
  have hY:ContinuousOn Y (Icc 0 (m.time u)):=fun t ht=>(h.solution ht).continuousAt.snd.continuousWithinAt
  have hne:(Icc 0 (m.time u)).Nonempty:=⟨0,le_rfl,h.period_pos.le⟩
  obtain ⟨l,hl,hL⟩:=isCompact_Icc.exists_isMinOn hne hY
  obtain ⟨r,_,hR⟩:=isCompact_Icc.exists_isMaxOn hne hY
  obtain ⟨s,hs,hs'⟩:=exists_between (lt_min (lt_min hb hp.pos) (h.upper l hl))
  obtain ⟨t,ht⟩:=exists_gt (max (max (1/b) p.A) (Y r))
  rw [lt_min_iff,lt_min_iff] at hs'
  rw [max_lt_iff,max_lt_iff] at ht
  obtain ⟨w⟩:=gauge v h hp hk hu hz hr hd he hc hs hs'.1.2 ht.1.2
    (fun _ hx=>⟨hs'.2.trans_le (hL hx),(hR hx).trans_lt ht.2⟩)
  refine ⟨⟨s,t,a,hs,hs'.1.2.trans ht.1.2,ha,w,fun y hy hn=>hg y hy ?_⟩⟩
  rw [mem_Ioo,not_and_or,not_lt,not_lt] at hn
  exact hn.imp (fun e=>e.trans_lt hs'.1.1) (fun e=>ht.1.1.trans_le e)
end Chambers.Skies.Median.Haven.Yew