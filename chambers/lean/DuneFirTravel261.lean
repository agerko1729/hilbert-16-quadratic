import DuneFirHigh261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

variable {g:ℝ→Params}
theorem High.grade (h:High p):Shelf.grade p=0:=by
  rw [←h.fair];unfold Shelf.grade Shelf.power Shelf.red Ascend.score
  rw [p.interpolate_e h.pos h.bank.ne',h.pole];ring
theorem High.near (h:High p) (hr:Reach f p):∀ᶠv in 𝓝 (codeP p),High (param v) → Reach f (param v):=by
  have hh:Good (param (codeP p)):=by simpa using h.toGood
  have hc:¬circuit (model (param (codeP p))):=by simpa using hr.2
  have hu:=Limit.simple_no_circuit (fun _ he=>(hh.pure _ he).ne') hh.toSun.infinity hc
  filter_upwards [(h.field hr.2 hr.1).bush hr.1,(Shelf.works hh.left).eventually hu] with v hv hu ha
  refine ⟨?_,hu⟩
  rw [Shelf.record]
  exact hv (by simpa using ha.rest.level) ha.grade
theorem touch_left (hs:s<t) (hc:ContinuousAt (fun u=>codeP (g u)) t)
    (hr:∀u∈Ico s t,Touch 2 true f (codeP (g u))):Touch 2 true f (codeP (g t)):=by
  intro hn
  obtain ⟨u,hu,hj⟩:=((show ∀ᶠu in 𝓝[<] t,u∈Ioo s t from Ioo_mem_nhdsLT hs).and
    ((hc.eventually (eventually_eventually_nhds.mpr hn)).filter_mono nhdsWithin_le_nhds)).exists
  exact hr u ⟨hu.1.le,hu.2⟩ hj
def Prior (g:ℝ→Params) (t:ℝ):=Top (g t) → (∀ᶠu in 𝓝[<] t,Good (g u) ∧ Top (g u))→¬Nonempty (Flight (g t).flipped)
theorem travel (h:Reach f (g s)) (hs:s≤t)
    (hc:∀u∈Icc s t,ContinuousAt (fun r=>codeP (g r)) u) (hk:∀u∈Icc s t,High (g u))
    (hr:∀u∈Ioc s t,Prior g u):Reach f (g t):=by
  refine Duets.forever (Q:=fun u=>Reach f (g u)) h ?_ ?_ t ⟨hs,le_rfl⟩
  · intro u hu he
    filter_upwards [(hc _ hu).eventually ((hk _ hu).near he)] with r hh hl
    rw [Shelf.recover] at hh;exact hh (hk _ hl)
  intro u hu hh
  have hj:=Ioc_subset_Icc_self hu
  have hv:=touch_left hu.1 (hc _ hj) (fun r hr=>(hh r hr).1)
  refine ⟨hv,(hk _ hj).calm (hr _ hu ((hk _ hj).top hv) ?_)⟩
  filter_upwards [Ioo_mem_nhdsLT hu.1] with r hr
  have ha:=hk r ⟨hr.1.le,(hr.2.trans_le hu.2).le⟩
  exact ⟨ha.toGood,ha.top (hh r ⟨hr.1.le,hr.2⟩).1⟩
end Chambers.Ascend.Dune.Glade.Fir