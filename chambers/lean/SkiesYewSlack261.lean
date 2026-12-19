import SkiesYewMargin261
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

variable {d e:ℝ} {v:Flight p}
structure Slack (v:Flight p) (d e:ℝ) where
  b:ℝ→ℝ
  f:ℝ→ℝ
  s:ℝ
  t:ℝ
  r:ℝ
  left:0<s
  pos:0<r
  smooth:∀y,0<y→HasDerivAt b (f y) y
  ct:∀y,0<y→ContinuousAt f y
  off:∀y,y∉Ioo s t→b y=0∧f y=0
  loss:∀y,0<y→f y+r*(1+y)≤factor v y*b y+debt v d e y
theorem Room.paste (h:Room v d e):Nonempty (Slack v d e):=by
  obtain ⟨a,ha,hg⟩:=h.margin
  let J:=fun y=>taper a (h.height y)
  let K:=fun y=>band a (h.height y)*h.slope y
  let F:=fun y=>factor v y*h.line.b y+debt v d e y-h.line.a*(1+y)
  let r:=min h.r h.line.a
  have hc(y):HasDerivAt J (K y) y:=(tangent ha _).comp y (h.grade y)
  have he(y):ContinuousAt K y:=by
    have hu:=band_cont ha
    unfold K Room.slope Room.height;fun_prop
  have hz(y)(hy:y∉Ioo h.s h.t):J y=0∧K y=0:=by
    obtain ⟨hh,hk⟩:=closed (a:=a) (h.away hy)
    exact ⟨hh,by unfold K;rw [hk,zero_mul]⟩
  refine ⟨⟨fun y=>J y*h.line.b y,fun y=>K y*h.line.b y+J y*F y,h.s,h.t,r,h.pos,lt_min h.lift h.line.pos,
    fun y hy=>(hc y).fun_mul (h.line.rate y hy),?_,?_,?_⟩⟩
  · intro y hy
    have hf:=regular (d:=d) (e:=e) v hy
    have hg:ContinuousAt h.line.b y:=(h.line.rate y hy).continuousAt
    have hF:ContinuousAt F y:=((hf.1.mul hg).add hf.2).sub (by fun_prop)
    exact ((he y).mul hg).add ((hc y).continuousAt.mul hF)
  · intro y hy;simp [(hz y hy).1,(hz y hy).2]
  intro y hy
  have hi:r*(1+y)≤h.r*(1+y):=mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hj:r*(1+y)≤h.line.a*(1+y):=mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  by_cases hh:y∈Ioo h.s h.t
  swap;simpa [(hz y hh).1,(hz y hh).2] using hi.trans (h.side y hy hh).le
  by_cases ht:a≤h.height y
  · dsimp only [K,J,F];rw [(full ha ht).1,(full ha ht).2];linarith only [hj]
  obtain ⟨hu,hv⟩:=hg _ (Ioo_subset_Icc_self hh) (lt_of_not_ge ht)
  obtain ⟨hk,hl⟩:=level ha (h.height y)
  have hK:K y*h.line.b y≤0:=by unfold K;rw [mul_assoc];exact mul_nonpos_of_nonneg_of_nonpos hl hv.le
  have hJ:J y∈Icc 0 1:=hk
  dsimp only [F]
  linarith only [hK,mul_le_mul_of_nonneg_left hj hJ.1,
    mul_le_mul_of_nonneg_left (hi.trans hu.le) (sub_nonneg.mpr hJ.2)]
end Chambers.Skies.Median.Haven.Yew