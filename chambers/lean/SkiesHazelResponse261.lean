import SkiesHazelAxis261
import SkiesHazelExclude261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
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

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Willow (Center)
variable {a:Patch→Plane} {q k:Data}
local notation "Solo" => Holly.Alone
open Willow (Ready alone_ready zone Fix fix)
variable {D:View→ℝ}
open Vale (depth Pin)
open FourCycles.Confinement (Signed)
namespace Weak
variable {H:Signed (field (model p)) (vertex p)}

def map (p:Params) (w:View):ℝ×Patch:=(w.1,pack p w.2)
def tag (p:Params) (a:Patch→Plane):Data→Plane:=a ∘ pack p
def factor (a:Patch→Plane) (H:Signed (field (model p)) (vertex p)):=Vale.Germ.scale a H ∘ map p
def response (a:Patch→Plane) (H:Signed (field (model p)) (vertex p)):=Vale.Germ.tuned a H ∘ map p
def funD (a:Patch→Plane) (H:Signed (field (model p)) (vertex p)) (w:View):=
    depth (pack p w.2)+w.1^2*response a H w
theorem map_reg (p:Params):ContDiff ℝ ⊤ (map p):=by unfold map pack;fun_prop
theorem tag_reg (ha:Pin p (vertex p) a):AnalyticAt ℝ (tag p a) (loadP p):=
  ha.smooth.comp (x:=loadP p) (pack_reg (ω:=⊤) p).contDiffAt.analyticAt
theorem tag_zero (ha:Pin p (vertex p) a):∀ᶠu in 𝓝 (loadP p),(fitP p u).field.eval (tag p a u)=0:=
  ((pack_reg (ω:=⊤) p).continuous.tendsto (loadP p)).eventually ha.trueAt
theorem depth_eq (p:Params) (w:Data):depth (pack p w)=w.2.2.2-roof p w.1 w.2.1 w.2.2.1:=rfl
theorem depth_reg (p:Params):ContDiff ℝ ⊤ (fun w:View=>depth (pack p w.2)):=by
  simp only [depth_eq,roof];fun_prop
variable (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p))
include h ha
theorem factor_reg:ContDiffAt ℝ 2 (factor a H) (site p 0):=
  (Vale.Germ.scale_two (H:=H) h ha).comp (f:=map p) (site p 0) ((map_reg p).of_le (by simp)).contDiffAt
theorem response_reg:ContDiffAt ℝ 2 (response a H) (site p 0):=
  (Vale.Germ.tuned_two (H:=H) h ha).comp (f:=map p) (site p 0) ((map_reg p).of_le (by simp)).contDiffAt
theorem reg:ContDiffAt ℝ 2 (funD a H) (site p 0):=
  ((depth_reg p).of_le (by simp)).contDiffAt.add ((contDiffAt_fst.pow 2).mul (response_reg h ha H))
theorem physical:∀ᶠw in 𝓝 (site p 0),0<w.1→HasRay (fitP p w.2).field (tag p a w.2) w.1∧0<factor a H w∧
    δ (fitP p w.2).field (tag p a w.2) w.1=w.1*factor a H w*funD a H w:=by
  have ht:Tendsto (map p) (𝓝 (site p 0)) (𝓝 (0,code p)):=(map_reg p).continuous.tendsto _
  filter_upwards [ht.eventually (Vale.Germ.physical h ha H),ht.eventually (Vale.Germ.open_formula h ha H)]
    with w hg he hw
  exact ⟨(hg hw).1,he hw⟩
end Weak
end Chambers.Skies.Median.Haven.Hazel