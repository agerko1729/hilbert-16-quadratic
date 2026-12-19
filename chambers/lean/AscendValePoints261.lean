import AscendValePress261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

theorem point_det (h : Mark p) : 0<det (model p) (vertex p) := by
  rw [←field_det,model_field];exact h.positive
theorem point_trace (h : Mark p) : ZeroTrace (field (model p)) (vertex p) :=
  Hopf.zeroTrace ((trace ..).symm.trans h.weak) (point_det h)
theorem point_zero' (h : Mark p) : vel (model p) (vertex p)=0 := (evalu ..).symm.trans h.zero

theorem order_exists (h : Mark p) (hs : Septic p) :
    ∃ P : LyapOrder (field (model p)) (vertex p) 6,0<P.c := by
  obtain ⟨hd,hc⟩ := h.third hs.1 hs.2
  have hz := point_trace h
  have ha : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hs.1
  exact ⟨order hz (F8 _ ha hd) hc.ne',mul_pos (by have := hz.wpos;positivity) hc⟩

def input (a : Patch → Plane) (u : Patch) := (model (form u),a u)
def target (B : Half H) (a : Patch → Plane) (z : Patch × Sites 3) := Hopf.chart B 3 (input a z.1,z.2)
def scoreJet (B : Half H) (a : Patch → Plane) (u : Patch) := target B a (u,0)
theorem input_base (ha : Pin p m a) : input a (code p)=(model p,m) := by simp [input,ha.point]
theorem input_reg (h : Index p) (ha : Pin p m a) : AnalyticAt ℝ (input a) (code p) :=
  (model_reg (v:=code p) h).prod ha.smooth

theorem target_smooth (h : Mark p) (ha : Pin p (vertex p) a) (B : Half H) :
    ContDiffAt ℝ 1 (target B a) (code p,0) := by
  have ht := (Hopf.chain B (point_trace h) (point_zero' h) 3).smooth 1
  have he := (input_reg h.toArea.toIndex ha).contDiffAt (n:=1)
  have hv : ContDiffAt ℝ 1 (fun z : Patch × Sites 3 => (input a z.1,z.2)) (code p,0) :=
    (he.comp (f:=fun z : Patch × Sites 3=>z.1) (code p,0) contDiffAt_fst).prodMk contDiffAt_snd
  rw [←input_base ha] at ht
  exact ht.comp (code p,0) hv

theorem target_zero (h : Mark p) (hs : Septic p) (ha : Pin p (vertex p) a) (B : Half H) :
    scoreJet B a (code p)=0 := by
  obtain ⟨P,_⟩ := order_exists h hs
  unfold scoreJet target
  rw [input_base ha]
  exact Hopf.chart_base B (point_trace h) (point_zero' h) (m:=3) P

theorem target_diff (h : Mark p) (ha : Pin p (vertex p) a) (B : Half H) :
    DifferentiableAt ℝ (scoreJet B a) (code p) :=
  ((target_smooth h ha B).comp (f:=fun z=> (z,(0:Sites 3))) (code p)
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero

def anchor (p : Params) := (model p,vertex p)
theorem moment (h : Mark p) (ha : Pin p (vertex p) a) (B : Half H) :
    ∀ᶠ z in 𝓝 (code p),∀ (_u : Mark (form z)) (i : Fin 3) n c d,
      FourCycles.Focus.General.Form (mode (field (model (form z))) (vertex (form z))) n c d →
      d≠0 → 2*i.val≤n-2 → scoreJet B a z i= (0:ℝ)^(n-2-2*i.val)*(Hopf.pref (anchor (form z)) (n-2)*d) := by
  have ht := (input_reg h.toArea.toIndex ha).continuousAt.tendsto
  rw [input_base ha] at ht
  filter_upwards [ht.eventually (Hopf.jet_form H),ha.vertex h] with z hz he u i n c d hd hn hv
  have h₀ : input a z=anchor (form z) := Prod.ext rfl (he u)
  rw [h₀] at hz
  unfold scoreJet target
  rw [h₀,Hopf.chart_coeff,Hopf.guide_self (w:=anchor (form z)) (point_zero' u)]
  exact hz _ _ _ hd hn (point_zero' u) (point_trace u) (2*i.val) hv

end Chambers.Ascend.Basin.Vale
