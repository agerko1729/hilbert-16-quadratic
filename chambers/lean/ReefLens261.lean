import ReefConvex261
import AscendValeInnerCore261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
theorem Home.flat (h:Home z):ZeroTrace (field (G (axis z))) mark:=
  Hopf.zeroTrace (Reef.speed _) (by rw [area];exact h.large)
abbrev Guide (z:Space):=Signed (field (G (axis z))) mark
namespace Lens
abbrev Beam:=Space×ℝ
open RootsChart
open Ascend.FlatSheet (divided)

abbrev Arg := (Beam × ℝ) × ℝ
def origin (z : Beam) : Arg := ((z,0),0)
def F₀ (F : Arg → ℝ) (v : Beam × ℝ) := F (v,0)
def Pulse (F : Arg → ℝ) := cut (cut (F₀ F) (fun _ => 0)) (fun _ => 0)
def factorT (F : Arg → ℝ) := cut F (fun _ => 0)
def pitch (F : Arg → ℝ) (v : Arg) := Pulse F v.1/factorT F v

variable {x : Beam} {F : Arg → ℝ}

theorem W_coeff (a : Beam) (F : Arg → ℝ) :
    Pulse F (a,0)=coeff 2 (fun r => F ((a,r),0)) := rfl

theorem factor (h : ∀ᶠ a in 𝓝 x, ∀ i<2, coeff i (fun r => F ((a,r),0))=0) :
    ∀ᶠ z in 𝓝 (origin x), F z=z.2*factorT F z+z.1.2^2*Pulse F z.1 := by
  filter_upwards [((continuousAt_fst (p:=origin x)).fst).eventually h] with z hz
  obtain ⟨⟨a,r⟩,d⟩ := z
  have h₀ : F₀ F (a,0)=0 := hz 0 (by decide)
  have h₁ : cut (F₀ F) (fun _ => 0) (a,0)=0 := hz 1 (by decide)
  have hm := divided F (a,r) d
  have he := divided (F₀ F) a r
  have hf := divided (cut (F₀ F) (fun _ => 0)) a r
  rw [hf,h₁,h₀] at he
  change F ((a,r),d)=d*factorT F ((a,r),d)+r^2*Pulse F (a,r)
  change F ((a,r),d)=F₀ F (a,r)+d*factorT F ((a,r),d) at hm
  rw [hm,he]
  unfold Pulse;ring

theorem W_smooth (h : Smooth F (origin x)) : Smooth (Pulse F) (x,0) := by
  have hz : Smooth (fun _ : Beam => (0:ℝ)) x := fun n => contDiffAt_const
  have hf : Smooth (F₀ F) (x,0) := fun n =>
    (h n).comp (x,0) (contDiffAt_id.prodMk contDiffAt_const)
  exact cut_smooth (cut_smooth hf hz rfl) hz rfl

theorem M_smooth (h : Smooth F (origin x)) : Smooth (factorT F) (origin x) :=
  cut_smooth h (fun _ => contDiffAt_const) rfl



def center (z:Space):Arg:=origin (z,0)
def enter (b:Beam) (d:ℝ):Site:=(b.1,b.2,d)
def read (a:Arg):Site:=enter a.1.1 a.2
def eye (v:Site):Hopf.Mark:=(G v,mark)
def args (a:Arg):=(Hopf.data (eye (read a)),a.1.2)
def gap (H:Guide z):=Signed.gap H ∘ args
variable (h:Home z) (H:Guide z)
theorem readC (a:Arg):AnalyticAt ℝ read a:=by apply ContDiffAt.analyticAt;unfold read enter;fun_prop
theorem eyeC (h:Ready w):AnalyticAt ℝ eye w:=h.reg.prod analyticAt_const
theorem argsC (h:Home z):AnalyticAt ℝ args (center z):=by
  have ht:AnalyticAt ℝ (eye ∘ read) (center z):=(eyeC h).comp_of_eq (readC _) rfl
  exact (Hopf.data_smooth.contDiffAt.analyticAt.comp ht).prod (analyticAt_snd.comp analyticAt_fst)
theorem smooth (h:Home z) (H:Guide z):Smooth (gap H) (center z):=fun _=>
  ((Signed.gap_analytic H).comp_of_eq (argsC h) rfl).contDiffAt
theorem phys (h:Home z) (H:Guide z):∀ᶠ a in 𝓝 (center z),0<a.1.2 →
    HasRay (field (G (read a))) mark a.1.2 ∧
    D (field (G (read a))) mark a.1.2=a.1.2*gap H a:=by
  have ht: Tendsto args (𝓝 (center z)) (𝓝 (FourCycles.Confinement.origin (field (G (axis z))) mark)):=
    (argsC h).continuousAt.tendsto
  filter_upwards [ht.eventually (FourCycles.Confinement.Hopf.hasRay H h.flat),ht.eventually (Signed.physical H)] with a ha hb hp
  have he: (field (G (read a))).eval mark=0:=(field_eval ..).trans (starts _)
  simp only [args,eye,Hopf.data,FourCycles.Flow.field_coefficients] at ha hb
  exact ⟨ha he hp,hb hp he⟩
end Lens
end Chambers.Rock.Reef