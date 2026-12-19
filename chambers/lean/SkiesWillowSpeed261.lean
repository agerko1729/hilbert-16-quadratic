import SkiesWillowStop261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Willow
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

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

open Holly (Touch Drift Below Span Vessel Band Ticket Top)
open Juniper (Good)
open Motion (Q)
variable {a:Base→Plane} {q k:Base} {D:Point→ℝ}

local notation "Solo" => Holly.Alone

def Tuned (p:Params) (x:ℝ) (D:Point→ℝ) (k:Base):=∃(S:Point→ℝ)(c:ℝ→ℝ),ContDiffAt ℝ 1 S (loc p x)∧
  0<col S (0,k) (loc p x)∧∀ᶠw:Point in 𝓝 (loc p x),0<w.1→0<c w.1∧col D rad w=c w.1*S w
theorem Ride.faster (h:Ride p x k) (hk:Tuned p x D k):
    ∃T∈𝓝 x,∀ᶠw in 𝓝 (loc p x,0),0<w.2→∀r∈T,0<r→col D rad (r,w.1.2)<col D rad (r,h.F w):=by
  obtain ⟨S,c,hs,hh,he⟩:=hk
  obtain ⟨T,hT,hk⟩:=h.improve hs hh
  obtain ⟨U,hU,he⟩:=zone (P:=fun r z=>0<r→0<c r∧col D rad (r,z)=c r*S (r,z)) he
  refine ⟨T∩U,inter_mem hT hU,?_⟩
  have h₀:Tendsto (fun w:Run=>w.1.2) (𝓝 (loc p x,0)) (𝓝 (base p)):=continuousAt_fst.snd
  filter_upwards [hk,h₀.eventually he,h.limit.eventually he] with w hk hl hr ht r hu hv
  rw [(hl _ hu.2 hv).2,(hr _ hu.2 hv).2]
  exact mul_lt_mul_of_pos_left (hk _ hu.1 ht) (hl _ hu.2 hv).1
def Ride.Keeps (h:Ride p x k) (D:Point→ℝ):=∀ᶠw in 𝓝 (loc p x,0),D (w.1.1,h.F w)=D w.1
theorem calibrated (hc:ContDiffAt ℝ 2 D (loc p x)) (hb:col D bias (loc p x)≠0) (hk:col D (0,k) (loc p x)=0):
    ∃h:Ride p x k,h.Keeps D:=by
  obtain ⟨g⟩:=fix hc (0,k) bias hb
  have he:=g.velocity hc hb
  rw [hk,zero_div,zero_smul,sub_zero] at he
  let h:Ride p x k:=⟨fun z=>(g.path z).2,g.smooth.snd,g.begins.mono (fun z hz=>congrArg Prod.snd hz),he.snd⟩
  refine ⟨h,?_⟩
  filter_upwards [g.level] with w hw
  have he:g.path w=(w.1.1,h.F w):=Prod.ext (by simp [Fix.path,Motion.travel,bias]) rfl
  rw [←he];exact hw
theorem lead (hL:0≤L) (hR:L<R)
    (hh:∀s∈Icc L R,Face p a D q s∧Face p a D k s∧(0<s→col D rad (s,q)<col D rad (s,k))):
    D (L,k)-D (L,q)<D (R,k)-D (R,q):=by
  let G:=fun t=>D (t,k)-D (t,q)
  have hd (t) (ht:t∈Icc L R):HasDerivAt G (col D rad (t,k)-col D rad (t,q)) t:=
    (sliceD (hh _ ht).2.1.diff).fun_sub (sliceD (hh _ ht).1.diff)
  have hm:StrictMonoOn G (Icc L R):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv,sub_pos]
    apply (hh _ (interior_subset ht)).2.2
    rw [interior_Icc] at ht;exact hL.trans_lt ht.1
  exact hm (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR
end Chambers.Skies.Median.Haven.Willow