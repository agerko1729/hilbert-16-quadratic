import SkiesLarchCable261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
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

open Trine
open Birch (trace_path site_eq)
variable {w u:Data} {V:ℝ→Deck} {F:ℝ→Patch} {T s:ℝ}
structure Chain (V:ℝ→Deck) (F:ℝ→Patch) (T:ℝ):Prop where
  pos:0<T
  ct:∀t∈Icc 0 T,Deck.Flow V F t
  has:∀t∈Icc 0 T,Cable (V t) (form (F t))
def laid (V:ℝ→Deck) (F:ℝ→Patch) (z:ℝ×ℝ):=put z.1 ((V z.2).pin (form (F z.2)))
theorem laid_eq {t:ℝ} (h:(V t).Placed (form (F t)) w) (s:ℝ):laid V F (s,t)=((atRate w s).f,(atRate w s).q):=by
  rw [laid,h.pin_eq,put,weak_move h.h h.weak];rfl
namespace Chain
variable (h:Chain V F T)
include h
theorem cont {z:ℝ×ℝ} (hz:z.2∈Icc 0 T):ContinuousAt (laid V F) z:=by
  have hr:=h.has _ hz
  have hv:=((h.ct _ hz).pin_cont hr.act.2.2.1.ne' hr.tree.left).comp (continuousAt_snd (p:=z))
  have hi:Continuous (fun u:(Coeff×Plane)×ℝ=>put u.2 u.1):=by
    apply Continuous.prodMk _ continuous_fst.snd
    exact SaddleForm.left_cont continuous_fst.fst (by unfold Chart.Tilt.matrix;fun_prop)
  exact hi.continuousAt.comp (f:=fun z:ℝ×ℝ=>((V z.2).pin (form (F z.2)),z.1)) (hv.prodMk continuousAt_fst)
theorem strip:∀ᶠs in 𝓝 (0:ℝ),∀t∈Icc 0 T, Radiant (laid V F (s,t))∧¬circuit (laid V F (s,t)).1:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hr:=h.has _ ht
  obtain ⟨w,hw⟩:=hr.act.install
  have he:laid V F (0,t)=(w.f,w.q):=by rw [laid_eq hw,Coast.weak_zero hw.h hw.weak]
  have hc:= (h.cont (z:=(0,t)) ht).tendsto
  rw [he] at hc
  exact hc.eventually ((show Radiant (w.f,w.q) from hw.pin_eq ▸ hr.lit).near.and
    (continuousAt_fst.eventually (Limit.simple_no_circuit hw.h.regular_roots hw.h.chart.infty.1 (hw.eq.symm ▸ hr.safe))))
theorem compares (hw:(V 0).Placed (form (F 0)) w) (hu:(V T).Placed (form (F T)) u):
    ∀ᶠs in 𝓝 (0:ℝ),s<0→Ready (atRate w s)∧Ready (atRate u s)∧Lane (-1) (atRate w s) (atRate u s):=by
  filter_upwards [h.strip] with s hs he
  have hr(t)(ht:t∈Icc 0 T)(x:Data)(hx:(V t).Placed (form (F t)) x):Ready (atRate x s):=by
    have hh:=hs t ht
    rw [laid_eq hx] at hh
    exact hh.1.ready (at_roots hx.h s) (at_neg hx.h he) hh.2
  refine ⟨hr _ ⟨le_rfl,h.pos.le⟩ _ hw,hr _ ⟨h.pos.le,le_rfl⟩ _ hu,?_⟩
  have hj:JoinedIn (Icc 0 T) 0 T:=((convex_Icc (0:ℝ) T:Convex ℝ _).isPathConnected ⟨0,le_rfl,h.pos.le⟩).joinedIn _ ⟨le_rfl,h.pos.le⟩ _ ⟨h.pos.le,le_rfl⟩
  let G:=fun t=>laid V F (s,t)
  have hc:ContinuousOn G (Icc 0 T):=fun t ht=>
    ((h.cont (z:=(s,t)) ht).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have hk(t)(ht:t∈Icc 0 T):∃w:Data,w.Roots∧Lifted (-1) w∧G t=(w.f,w.q):=by
    obtain ⟨x,hx⟩:=(h.has t ht).act.install
    exact ⟨_,at_roots hx.h s,(hr t ht x hx).2.1,laid_eq hx s⟩
  have hl:=trace_path hj hc hk
  unfold G at hl
  rw [laid_eq hw,laid_eq hu,site_eq (at_roots hw.h s),site_eq (at_roots hu.h s)] at hl
  exact hl
end Chain
end Chambers.Skies.Median.Haven.Larch