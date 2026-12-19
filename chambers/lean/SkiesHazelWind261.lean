import SkiesHazelBridge261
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
open FourCycles
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Bautin.Sky (Flight off dip res)
open Dune.Course (Lift)
open FourCycles.Variation (κ)
open Bautin.Sky.Press (stroke V levy)
variable {c:Params} {z:Data} {a:ℝ}

def wind (p:Params) (z:Data):=∀ᶠw:Data×Data in 𝓝 (loadP p,z),Span (fitP p w.1)→pushes (fitP p w.1) w.2
theorem pack_reg (p:Params):ContDiff ℝ ω (pack p):=by unfold pack;fun_prop
theorem zeroK (h:Mark p):κ p=0:=by
  have hh: -p.R p.A=0:=(div_eq_zero_iff.mp h.pole).resolve_right (add_pos zero_lt_one h.toArea.pos).ne'
  unfold κ;rw [hh,zero_div]
theorem data_ct (h:Area p):ContinuousAt (fun u:Data=>V (fitP p u)) (loadP p) ∧
    ContinuousAt (fun u:Data=>κ (fitP p u)) (loadP p):=by
  have hA:=h.pos
  have hq:=h.bank
  have hk:=h.k_pos
  unfold Params.k at hk
  simp only [V,Params.direction,FourCycles.Variation.b₀,FourCycles.Variation.lam,κ,Params.k,Params.R,Params.xNull_eq,Params.t,fitP,pack,Basin.form,loadP]
  constructor <;> fun_prop (disch:=positivity)
theorem windy (h:Mark p) (hS:Span p) (ht:0<t):wind p (sweep p t):=by
  let z:=sweep p t
  let u:Data×Data:=(loadP p,z)
  obtain ⟨b,hb,s,r,hr,hg⟩:=Bulge.universal h.toArea hS.q hS.C
  have hs:stroke p (bare z)= -1:=by unfold stroke z bare sweep;exact neg_div_self (Juniper.stem hS).ne
  have hx:coeffE p.A p z=0:=by unfold coeffE;rw [hs];unfold z sweep;dsimp;ring
  have hy:coeffJ p.A p z-leak p b z=0:=by unfold coeffJ leak;rw [hs,zeroK h];unfold z sweep;simp
  obtain ⟨hv,hk⟩:=data_ct h.toArea
  have hv:ContinuousAt (fun w:Data×Data=>V (fitP p w.1)) u:=hv.comp (f:=Prod.fst) (x:=u) continuousAt_fst
  have hk:ContinuousAt (fun w:Data×Data=>κ (fitP p w.1)) u:=hk.comp (f:=Prod.fst) (x:=u) continuousAt_fst
  have hm:ContinuousAt (fun w:Data×Data=>stroke (fitP p w.1) (bare w.2)) u:=continuousAt_snd.fst.div hv.fst (Juniper.stem hS).ne
  have he:ContinuousAt (fun w:Data×Data=>coeffE p.A (fitP p w.1) w.2) u:=
    (continuousAt_snd.snd.snd.fst.sub (hm.mul hv.snd.fst)).add (continuousAt_const.mul continuousAt_snd.snd.fst)
  have hj:ContinuousAt (fun w:Data×Data=>coeffJ p.A (fitP p w.1) w.2-leak (fitP p w.1) b w.2) u:=
    ((continuousAt_snd.snd.snd.snd.sub (hm.mul hv.snd.snd)).sub (continuousAt_const.mul continuousAt_snd.snd.fst)).sub ((hm.mul hk).abs.div_const _)
  have ha:ContinuousAt (fun w:Data×Data=> -(w.2.2.1*r/2)) u:=by fun_prop
  have hh: -(z.2.1*r/2)<0:=neg_neg_of_pos (half_pos (mul_pos ht hr))
  have hc:ContinuousAt (fun w:Data×Data=>pack p w.1) u:=by unfold pack;fun_prop
  have hC:ContinuousAt (fun w:Data×Data=>w.2.2.1) u:=by fun_prop
  unfold wind
  filter_upwards [hc.eventually hg,ha.eventually_lt he (hh.trans_eq hx.symm),
    ha.eventually_lt hj (hh.trans_eq hy.symm),hC.eventually_const_lt ht] with w hw he hj ht hS
  exact bridge hS h.toArea.pos hb hr ht (hw hS) he hj
end Chambers.Skies.Median.Haven.Hazel