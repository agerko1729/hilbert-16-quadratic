import SkiesHollyBelow261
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

abbrev Room:=ℝ×Coeff×Plane
def pack (w:Coeff×Plane):Room:=(tr w.1 w.2,w)
def tread (z:Room):Coeff:=z.2.1+ ![-(vel z.2.1 z.2.2).1-(z.1-tr z.2.1 z.2.2)*z.2.2.1,
    z.1-tr z.2.1 z.2.2,0,0,0,0,-(vel z.2.1 z.2.2).2,0,0,0,0,0]
theorem pack_ct:Continuous pack:=Zeros.tr_continuous.prodMk continuous_id
theorem tread_ct:Continuous tread:=by
  unfold tread
  apply Continuous.add (by fun_prop)
  apply continuous_pi;intro i;fin_cases i <;> simp [tr,vel,hom] <;>fun_prop
theorem unpack (w:Coeff×Plane) (he:vel w.1 w.2=0):tread (pack w)=w.1:=by
  ext i;fin_cases i <;> simp [tread,pack,he]
theorem tread_eval (z:Room):vel (tread z) z.2.2=0:=by
  simp [tread,vel,hom,Prod.ext_iff];constructor <;> ring
theorem tread_trace (z:Room):tr (tread z) z.2.2=z.1:=by simp [tread,tr];ring
theorem paved {l:Coeff} (h:Chambers.Hopf.SimpleMark l m) (hg:Chambers.Hopf.first l m≠0)
    (hk:Ash.holds 1 f (l,m)):∀ᶠw:Coeff×Plane in 𝓝 (l,m),vel w.1 w.2=0→tr w.1 w.2<0→
    w.1∈U∧(Affine.sizes w.1 w.2).1=1∧JoinedIn U f (Ash.out w.1):=by
  have hb:TraceWall.Fair l:=TraceWall.fair h.simple h.infinite h.hyperbolic h.nocircuit (by
    rintro q ⟨he,hd,hq⟩;rwa [h.only q he hd hq])
  let a:=pack (l,m)
  have hj:tread a=l:=unpack _ h.zero
  have hc:Tendsto (fun w:Room=>(tread w,w.2.2)) (𝓝 a) (𝓝 (l,m)):=by
    have he:=(tread_ct.prodMk continuous_snd.snd).tendsto a
    rw [hj] at he;exact he
  have hu:∀ᶠw in 𝓝 a,w.1<0→tread w∈U:=by
    filter_upwards [hc.eventually h.near_finite,hc.fst_nhds.eventually hb] with w he hg ht
    exact hg (he (tread_eval w) ((tread_trace w).trans_ne ht.ne))
  obtain ⟨R,hR,hh⟩:=Metric.mem_nhds_iff.mp hu
  let T:=Metric.ball a R∩{w:Room|w.1<0}
  have ht:Convex ℝ T:=(convex_ball a R).inter ((convex_Iio (𝕜:=ℝ) 0).linear_preimage (LinearMap.fst ℝ ℝ (Coeff×Plane)))
  have hp:∀ᶠw in 𝓝 (l,m),pack w∈Metric.ball a R:=(pack_ct.tendsto _).eventually (Metric.ball_mem_nhds a hR)
  obtain ⟨u,hu,hs,hf⟩:=mem_closure_iff_nhds.mp hk _ hp
  have hn:pack u∈T:=⟨hu,by change tr u.1 u.2<0;simpa using hs.1.2⟩
  filter_upwards [hp] with w hw he hg
  have ha:JoinedIn U u.1 w.1:=by
    rw [←unpack u hs.1.1,←unpack w he]
    apply (((ht.isPathConnected ⟨_,hn⟩).joinedIn _ hn _ ⟨hw,hg⟩).map tread_ct.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩;exact hh hz.1 hz.2
  have hd:=Bautin.same_count (mk_eq_of_joined ha.symm.joined_subtype)
  exact ⟨ha.target_mem,hd.trans (congrArg Prod.fst hs.2.2),hf.trans (Ash.out_join ha)⟩
end Chambers.Skies.Median.Haven.Holly