import SkiesHazelResponse261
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

theorem value0 (q:Data):funD a H (0,q)=depth (pack p q):=by simp [funD]
theorem closed (hq:Solo (fitP p q) (tag p a q)):funD a H (0,q)<0:=by
  rw [value0]
  exact (height_eq hq.span.range).symm.trans_lt hq.R_A
variable (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p))
include h ha
theorem see:∀ᶠw in 𝓝 (site p 0),Face p (tag p a) (funD a H) w.2 w.1:=by
  filter_upwards [(reg h ha H).eventually (by norm_num),(factor_reg h ha H).eventually (by norm_num),
    eventually_eventually_nhds.mpr (physical h ha H)] with w hw hk he
  obtain ⟨r,q⟩:=w
  have hD:=hw.differentiableAt (by norm_num)
  refine ⟨hD,fun hr=>?_⟩
  obtain ⟨hy,hc,hg⟩:=he.self_of_nhds hr
  refine ⟨hy,_,mul_pos hr hc,hg,fun hz=>?_⟩
  have hj:ContinuousAt (fun t:ℝ=>(t,q)) r:=by fun_prop
  have he:δ (fitP p q).field (tag p a q) =ᶠ[𝓝 r] fun t=>t*factor a H (t,q)*funD a H (t,q):=by
    filter_upwards [hj.eventually he,Ioi_mem_nhds hr] with t ht hh using (ht hh).2.2
  have hu:=((hasDerivAt_id' r).fun_mul (sliceD (hk.differentiableAt (by norm_num)))).fun_mul (sliceD hD)
  rw [he.deriv_eq,hu.deriv,hz,mul_zero,zero_add]
theorem chart (hg:grade p=0):Chart p (tag p a) 0 (funD a H):=by
  have hv:tag p a (loadP p)=vertex p:=ha.point
  refine ⟨reg h ha H,hv.symm ▸ Willow.weak_center h hg,see h ha H,?_,
    Eventually.of_forall fun _ hv _=>closed hv,fun T hT=>⟨0,mem_of_mem_nhds hT,le_rfl,.inr ⟨rfl,rfl⟩,
    Eventually.of_forall fun _ hv=>closed hv⟩⟩
  have ht:Tendsto (pack p) (𝓝 (loadP p)) (𝓝 (code p)):=(pack_reg (ω:=⊤) p).continuous.tendsto _
  filter_upwards [ht.eventually (Index.stays (v:=code p) h.toArea.toIndex),continuousAt_fst.eventually_const_lt h.toArea.pos]
    with w hi hp hv
  have hd:=hv rfl
  rw [value0] at hd
  have hr: (fitP p w).R (fitP p w).A<0:=(height_eq (hi.range hp)).trans_lt hd
  exact div_pos (neg_pos.mpr hr) (add_pos zero_lt_one hp)
end Weak
end Chambers.Skies.Median.Haven.Hazel