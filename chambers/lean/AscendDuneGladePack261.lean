import AscendDuneGladeGround261
import AscendDuneRillTight261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open WideLast (tail_le)
local notation "tail"=>WideLast.tail
structure Pack where
  chart:Params
  src:Plane
  w:BasePoint chart src
  v:ℕ→Params
  a:ℕ→Plane
  r:ℕ→ℝ
  fields:Tendsto (fun n=>codeP (v n)) atTop (𝓝 (codeP chart))
  marks:Tendsto a atTop (𝓝 src)
  edges:∀n,Cross (v n) (a n) (r n)
  flat:∀n,0≤deriv (Δ (v n) (a n)) (r n)
namespace Pack
variable (h:Pack)
def LimitRoot (r:ℝ):=(r=0∧h.chart.field.trace h.src=0)∨Cross h.chart h.src r
theorem tight:∃ (φ:ℕ→ℕ) (_:StrictMono φ) (c:ℝ),h.LimitRoot c∧Tendsto (fun n=>h.r (φ n)) tail (𝓝 c):=by
  let q:=h.v
  have hq:=h.w.toSun.left
  have hc:ChamberPeriodicLimit.converges (fun n=>(q n).field) h.chart.field:=by
    have hk:1+2*(codeP h.chart).1.1≠0:=h.w.toSun.range.2.2.2
    have hr:ContinuousAt (fun z:Shelf.Site=>Flow.coefficients (param z).field) (codeP h.chart):=by
      apply continuousAt_pi.mpr
      intro i
      fin_cases i <;> simp [Flow.coefficients,Shelf.form,Params.field] <;>
        fun_prop (disch:=first | exact hk | exact pow_ne_zero _ hk)
    simpa [q,Function.comp_def,ChamberPeriodicLimit.converges] using hr.tendsto.comp h.fields
  choose G P r hmem hG hs hr ht using fun n => Ascend.middle_hits (h.edges n) (h.flat n)
  have H:ChamberFlightConvergence.Returns q h.a G true P r :=
    ⟨fun n => (h.edges n).zero,hs,hG,hr,Eventually.of_forall ht⟩
  have hd := h.w.positive
  have hz:ChamberFlightGap.Clear true h.chart h.src := h.w.clear
  have hgap : ChamberFlightGap.lesser true h.chart < ChamberFlightGap.greater true h.chart := by
    change h.chart.γ< -h.chart.k*h.chart.C
    have ht : h.chart.θ<0:=h.w.angle
    rw [Saddle.theta_eq] at ht
    linarith only [(div_lt_iff₀ (show 0<h.chart.k from h.w.toSun.k_pos)).mp (show h.chart.γ/h.chart.k< -h.chart.C by linarith only [ht])]
  let b (n : ℕ) := launch (h.a n) (h.r n)
  rcases ChamberFlightConvergence.sequence H hc h.marks
    ⟨h.w.toSun.pos,hq,h.w.toSun.right⟩ hd hgap hz with hu|hu
  · have hbt : Tendsto (fun n => (b n).1) atTop (𝓝 h.src.1) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [hu.2 ε he] with n hn
      have hm := hn (b n) (hmem n)
      have hv := ChamberFlightRadius.euclid_sq (b n-h.src)
      rw [Real.dist_eq,abs_lt]
      simp only [Prod.fst_sub] at hv
      have hpos := ChamberFlightRadius.euclid_nonneg (b n-h.src)
      constructor <;> nlinarith only [hv,hm,hpos,he,sq_nonneg (b n-h.src).2]
    refine ⟨id,strictMono_id,0,.inl ⟨rfl,hu.1⟩,?_⟩
    simpa [b,launch] using (hbt.sub h.marks.fst_nhds).mono_left tail_le
  obtain ⟨_,_,L,hL,U,φ,J,_⟩ := hu
  have hnear (V : Set Plane) (ho : IsOpen V) (hs : Set.range U.z⊆V) :
      ∀ᶠ n in (tail:Filter ℕ), b (φ n)∈V := by
    filter_upwards [(J.limit.eventually_subset ho hs).filter_mono tail_le] with n hn
    rw [(hL (φ n)).1] at hn
    exact hn (hmem _)
  obtain ⟨D,hD⟩ := U.compact.isBounded.subset_ball (0:Plane)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:Plane) D).ultrafilter_le_nhds' (WideLast.tail.map (b ∘ φ))
    ((hnear _ Metric.isOpen_ball hD).mono fun _ h => Metric.ball_subset_closedBall h)
  change Tendsto (fun n => b (φ n)) tail (𝓝 x) at hx
  have hxU : x∈Set.range U.z := by
    by_contra hm
    obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (U.compact.isClosed.isOpen_compl.mem_nhds hm)
    have hh : Set.range U.z⊆(Metric.closedBall x (d/2))ᶜ := by
      intro w hw h'
      exact hs (Metric.closedBall_subset_ball (half_lt_self hd) h') hw
    obtain ⟨n,hn,hg⟩ := ((hnear _ Metric.isClosed_closedBall.isOpen_compl hh).and
      (hx.eventually (Metric.ball_mem_nhds _ (half_pos hd)))).exists
    exact hn (Metric.ball_subset_closedBall hg)
  let c := x.1-h.src.1
  have hm := (h.marks.comp J.limit.mono.tendsto_atTop).mono_left tail_le
  have ht : Tendsto (fun n => h.r (φ n)) tail (𝓝 c) := by
    simpa [b,c,launch] using hx.fst_nhds.sub hm.fst_nhds
  have hy : x.2=h.src.2 := tendsto_nhds_unique (by simpa [b,launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch h.src c=x := by ext <;> simp [launch,c,hy]
  have hpos : 0<c := by
    have hv := ge_of_tendsto ht (Eventually.of_forall fun n => (h.edges (φ n)).ray.pos.le)
    rcases hv.eq_or_lt with he|he
    swap;exact he
    rw [←he] at ha
    have hzero : h.chart.field.eval x=0 := by rw [←ha];simpa [launch,show ((0,0):Plane)=0 from rfl] using h.w.base.1
    obtain ⟨t,ht⟩ := hxU
    exact (U.regular t (ht.symm ▸ hzero)).elim
  obtain ⟨_,_,hu⟩ := J.returns
  have hp := hu.periodic
  have hr := disk_return hp J.enclosed h.w.base.1 (horiz _) hpos (ha.symm ▸ hxU) c ⟨hpos,le_rfl⟩
  have hd := periodic_fixed hp J.enclosed h.w.base.1 (horiz _) hpos (ha.symm ▸ hxU)
  exact ⟨φ,J.limit.mono,c,.inr ⟨h.w.base.1,h.w.base.2.1,hr,hd⟩,ht⟩

end Pack

end Glade

end Chambers.Ascend.Dune
