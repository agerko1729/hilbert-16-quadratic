import SkiesYewSweep261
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
theorem ramp (hp:Area p) (hd:0<d) (he:0<e) (hs:0<s) (_ht:s<p.A) (_hu:p.A<t)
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
structure Gauge (v:Flight p) (d e s t:ℝ) where
  b:ℝ→ℝ
  a:ℝ
  pos:0<a
  rate:∀y,0<y→HasDerivAt b (factor v y*b y+debt v d e y-a*(1+y)) y
  low:b s<0
  high:0<b t

theorem gauge (v:Flight p) (h:Regular m p D u) (hp:Area p) (hk:0<κ p)
    (hu:u.2=base p) (hz:D u=0) (hr:col D rad u=0)
    (hd:0<d) (he:0<e) (hc:col D (pull p d e) u≤0)
    (hs:0<s) (hL:s<p.A) (hR:p.A<t) (hv:∀x∈Icc 0 (m.time u),(m.run u x).2∈Ioo s t):
    Nonempty (Gauge v d e s t):=by
  obtain ⟨b,hB,hD⟩:=launch v d e hs (pole p s)
  have hP:pole p t<b t:=by
    by_contra! hn
    exact (advantage v h hp hk hu hz hr hD (fun x hx=>ramp hp hd he hs hL hR hD hB.ge hn (hv x hx))).not_ge hc
  have h₀:b s<0:=hB.trans_lt (div_neg_of_pos_of_neg (sq_pos_of_pos hs) (sub_neg.mpr hL))
  have h₁:0<b t:=(div_pos (sq_pos_of_pos (hp.pos.trans hR)) (sub_pos.mpr hR)).trans hP
  obtain ⟨z,hZ,hG⟩:=linear s 0 (factor v) (fun y=>1+y) hs
    (fun y hy=>(regular (d:=d) (e:=e) v hy).1) (by intros;fun_prop)
  have hm:Continuous (fun a:ℝ=>b t-a*z t):=by fun_prop
  have hn:=hm.continuousAt.eventually_const_lt (show 0<b t-0*z t by simpa)
  obtain ⟨a,ha,hv⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),0<a from self_mem_nhdsWithin).and (hn.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨fun y=>b y-a*z y,a,ha,fun y hy=>?_,by simpa [hZ],hv⟩⟩
  apply ((hD _ hy).fun_sub ((hG _ hy).const_mul _)).congr_deriv
  rw [split v d e _ hy];ring
end Chambers.Skies.Median.Haven.Yew