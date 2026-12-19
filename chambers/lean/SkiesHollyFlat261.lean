import SkiesHollyDrift261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

open FourCycles.Confinement FourCycles.Focus.General
theorem Touch.not_hyp (h:Touch p m x):¬p.field.hyperbolic (Set.range h.hit.L.z):=by
  have hn:=h.slope
  rw [delta_eq h.hit.ray h.zero] at hn
  obtain ⟨G,he,hP⟩:=h.hit.ray.orbit h.zero h.hit.fix
  have hh:launch m x∈G∩markRay m:=he.symm ▸ mem_singleton _
  rw [h.hit.periodic.eq_of_mem hP.periodic h.hit.launch_mem hh.1]
  rintro ⟨Q,s,hQ,hg⟩
  exact hg ((hQ.deriv_eq hP).trans (sub_eq_zero.mp hn))
theorem Drift.flat (h:Drift p m) (ht:p.field.trace m=0) (hg:h.Pick 0)
    (hs:∀n,(fit p (h.coeffs n)).field.trace (h.tags n)<0):Chambers.Hopf.first (model p) m=0:=by
  by_contra hn
  obtain ⟨φ,hφ,hr⟩:=hg
  have hz:vel (model p) m=0:=(evalu ..).symm.trans h.vessel.zero
  have ht:tr (model p) m=0:=(Ascend.trace ..).symm.trans ht
  have hd:0<det (model p) m:=by rw [←field_det,model_field];exact h.vessel.det
  obtain ⟨R,hR,hK⟩:=Chambers.Hopf.cubic hz ht hd hn
  obtain ⟨b,hb,hh⟩:=shrinks (Chambers.Hopf.zeroTrace ht hd) hR
  let g:=fun n=>fit p (h.coeffs (φ n))
  let a:=h.tags∘φ
  let k:=fun n=>h.meets (φ n)
  have hm:Tendsto (fun n=>(model (g n),a n)) tail (𝓝 (model p,m)):=
    ((((fit_cont p).tendsto _ |>.comp h.coeff).prodMk_nhds h.tag).comp hφ.tendsto_atTop).mono_left tail_le
  have hu:Continuous (fun z:Plane×ℝ=>launch z.1 z.2):=by unfold launch;fun_prop
  have hl:Tendsto (fun n=>launch (a n) (h.rad (φ n))) tail (𝓝 m):=by
    simpa [Function.comp_def,launch,show ((0,0):Plane)=0 from rfl] using (hu.tendsto (m,0)).comp (hm.snd_nhds.prodMk_nhds hr)
  obtain ⟨n,hk,hp,hy⟩:=((hm.eventually (hK 1 zero_lt_one)).and
    ((((Chambers.Hopf.params.tendsto _).comp hm).eventually hh).and (hl.eventually (Metric.ball_mem_nhds _ hb)))).exists
  simp only [Function.comp_apply,model_field,Flow.field_coefficients] at hp
  let c:Touch (g n) (a n) (h.rad (φ n)):=k n
  have ha:Set.range c.hit.L.z∈Chambers.Hopf.small (model (g n)) (a n) R:=by
    simp only [Chambers.Hopf.small,model_field]
    exact ⟨c.hit.periodic,hp (horiz _) c.zero _ c.hit.periodic c.hit.surrounds ⟨_,c.hit.launch_mem,hy⟩⟩
  have hj:=hk ((evalu ..).symm.trans c.zero)
  have hv:tr (model (g n)) (a n)<0:=(Ascend.trace ..).symm.trans_lt (hs _)
  rcases (mul_ne_zero hv.ne hn).lt_or_gt with he|he
  · obtain ⟨G,hG,_,hf⟩:=hj.2 he
    rw [hf,mem_singleton_iff] at ha
    rw [model_field,←ha] at hG
    exact c.not_hyp hG.2
  rw [hj.1 he] at ha
  exact ha
end Chambers.Skies.Median.Haven.Holly