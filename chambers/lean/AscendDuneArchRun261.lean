import AscendDuneArchCup261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

def Runs (f:Coeff) (p:Params):=Near f p ∧ Ascend.score p<0
def OpenEnd (f:Coeff):=∀p x,¬Hook f p x
theorem Runs.nurse (h:Runs f p) (hn:OpenEnd f):Nurture 1 false (codeP p):=
  h.1.blank ⟨h.2,fun x hx=>hn p x ⟨h.1,h.2,hx⟩⟩
def March (p:Params):=Good p ∧ p.θ<0 ∧ p.α=0 ∧ Side p
theorem run (h:Runs f (g s)) (hn:OpenEnd f) (ht:s≤t)
    (ha:∀x∈Icc s t,ContinuousAt (fun u=>codeP (g u)) x ∧ (codeP (g x)).2.2.2=0 ∧
      ContinuousAt (fun u=>Ascend.score (g u)) x ∧ March (g x))
    (hb:∀x∈Ioc s t,¬Nonempty (Flight (g x).flipped)):Runs f (g t):=by
  apply Duets.forever (Q:=fun t=>Runs f (g t)) h _ _ t ⟨ht,le_rfl⟩
  · intro x hx hh
    have hu:Weak (param (codeP (g x))):=by simpa using hh.1.toWeak
    filter_upwards [(ha _ hx).1.eventually (hu.near.and (hh.1.touch.keep (hh.nurse hn))),
      (ha _ hx).2.2.1.eventually_mem (Iio_mem_nhds hh.2)] with y hy hs hr
    have he:=(ha _ hr).2.1
    exact ⟨⟨by simpa using hy.1 he,hy.2 he⟩,hs⟩
  intro x hx hh
  obtain ⟨hu,_,hv,hg,hl,he,hI⟩:=ha _ (Ioc_subset_Icc_self hx)
  have hs:=cannot_cross hg he hI hx.1 hu hv hh
  have hf:=Before.touch (fun y hy=>(hh y hy).1) hx.1 hu
  exact ⟨⟨⟨hg,hl,he,fun hc=>(hg.toSun.emits hg.pure hc).elim (dark (hg.rest he) hg hl hs hf) (hb _ hx)⟩,hf⟩,hs⟩

theorem rise (h:Runs f p) (hn:OpenEnd f) (hs:Side p) (ht:p.β≤t):Runs f (point p p.A t):=by
  let g:=point p p.A
  have hS:=h.1.toSun
  have hg:Runs f (g p.β):=by simpa [g,self h.1.toWeak.rest]
  apply run hg hn ht
  · intro x hx
    have he:(fun u=>Ascend.score (g u))=fun u=>(p.q*p.A-p.k)*u+p.k*(1+p.A)^2*p.θ:=by
      funext u;unfold Ascend.score g;rw [(zeros hS hS.pos).2];rfl
    refine ⟨?_,by simp [g,chart],?_,above h.1.toGood h.1.pole h.1.angle hx.1,h.1.angle,(zeros hS hS.pos).1,hs⟩
    · simp only [g,recorded,chart];fun_prop
    rw [he];fun_prop
  intro x hx
  obtain ⟨u,hu,m,z,w⟩:=Channel.hot (h.nurse hn) h.1.toWeak.rest (mul_pos h.1.pos (sub_pos.mpr hx.1))
  exact w.heat_back h.1.angle (rose h.1.toWeak.rest hx.1 hu.2)
theorem trek (h:Runs f p) (hn:OpenEnd f) (hs:Side p) (hS:Quiet p) (ht:p.A≤t) (hu:t<largeRadius p):
    Runs f (point p t p.β):=by
  let g:=fun x=>point p x p.β
  have hg:Runs f (g p.A):=by simpa [g,self h.1.toWeak.rest]
  have hh (x:ℝ) (hx:x∈Icc p.A t):March (g x):=by
    have h₀:=hx.2.trans_lt hu
    exact ⟨uphill h.1.toGood h.1.pole h.1.angle hx.1
       (h₀.trans (hierarchy h.1.toSun hs.1).2).le le_rfl,h.1.angle,(zeros h.1.toSun (h.1.pos.trans_le hx.1)).1,hs.1,h₀⟩
  apply run hg hn ht
  · intro x hx
    refine ⟨?_,by simp [g,chart],?_,hh _ hx⟩
    · simp only [g,recorded,chart];fun_prop
    have he:(fun u=>Ascend.score (g u))=ᶠ[𝓝 x] fun u=>(p.q*u-p.k)*p.β+p.k*(1+u)^2*p.θ:=by
      filter_upwards [Ioi_mem_nhds (h.1.pos.trans_le hx.1)] with y hy
      unfold Ascend.score g;rw [(zeros h.1.toSun hy).2];rfl
    exact (show ContinuousAt (fun u=>(p.q*u-p.k)*p.β+p.k*(1+u)^2*p.θ) x by fun_prop).congr_of_eventuallyEq he
  intro x hx
  obtain ⟨hw,hθ,ha,_⟩:=hh _ (Ioc_subset_Icc_self hx)
  apply rear (hw.rest ha) hθ
  unfold Quiet g;rw [(zeros h.1.toSun (h.1.pos.trans hx.1)).2]
  exact hS
theorem negative (h:Near f p) (he:Ascend.score p<0) (hn:OpenEnd f):Balance.Home false f:=by
  rcases le_or_gt p.q (1/3) with hq|hq
  · exact low h hq
  rcases le_or_gt (largeRadius p) p.A with hr|hr
  · exact boundary h hq hr he
  obtain ⟨a,ha,hb⟩:=exists_between (max_lt hr (hierarchy h.toSun hq).1)
  obtain ⟨hA,hm⟩:=max_lt_iff.mp ha
  let t:=max (star p a) (max p.β (3*(-p.θ)))
  let v:=point p p.A t
  have hu:Runs f v:=rise ⟨h,he⟩ hn ⟨hq,hr⟩ ((le_max_left ..).trans (le_max_right ..))
  have hy:v.β=t:=(zeros h.toSun h.pos).2
  have hp:Quiet v:=by rw [Quiet,hy];exact (le_max_right ..).trans (le_max_right ..)
  let w:=point v a v.β
  have hw:Runs f w:=trek hu hn ⟨hq,hr⟩ hp hA.le hb
  have hW:w.β=t:=((zeros hu.1.toSun (h.pos.trans hA)).2).trans hy
  have hf:=hw.2
  rw [score_star hw.1.toSun hm,hW] at hf
  exact (hf.not_ge (mul_nonneg (tail h.toSun hm).le (sub_nonneg.mpr (le_max_left ..)))).elim
end Arch

end Chambers.Ascend.Dune
