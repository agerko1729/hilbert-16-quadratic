import SkiesPoplarGlide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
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
open Vale (Pin depth)
open FourCycles.Confinement (Signed)
variable {i:Patch→Plane} {H:Signed (field (model p)) (vertex p)}

open Sycamore (Sequence)
open Basin.Peak (tail tail_le)
def Board (f:Coeff) (i:Patch→Plane):Set SurfacePair:={w|(w.2,i w.2)∈Trip f∧Cross (form w.2) (i w.2) w.1}
theorem gathers (h:Sequence v f b p (vertex p) y) (hi:Pin p (vertex p) i) (hx:h.Pick x):
    (x,code p)∈closure (Board f i):=by
  obtain ⟨φ,hφ,hr⟩:=hx
  have hh:=((h.fields.prodMk_nhds h.point).comp hφ.tendsto_atTop).mono_left tail_le
  apply mem_closure_of_tendsto (hr.prodMk_nhds hh.fst_nhds)
  filter_upwards [hh.eventually hi.only] with n hn
  let m:=φ n
  have he:i (code (h.atN m))=h.marks m:=hn (h.valid m).zero
  change (code (h.atN m),i (code (h.atN m)))∈Trip f∧Cross (h.atN m) (i (code (h.atN m))) (h.radius m)
  rw [he];exact ⟨⟨(h.valid m).toTwin,(h.valid m).same⟩,(h.hit m).1⟩
theorem shallow {z:Patch} (h:Scene i v a s z) (hv:Twin (form z) (i z)):Vale.depth z<0:=by
  have hd:Vale.depth z≤0:=by
    have he:=hv.a.alpha
    unfold Params.α at he
    rw [Ascend.height_eq h.small.range,le_div_iff₀ (add_pos zero_lt_one hv.a.pos),zero_mul,neg_nonneg] at he
    exact he
  refine hd.lt_of_ne fun e=>?_
  obtain ⟨hw,hh⟩:=h.bud e
  exact hv.sink.ne (hh.symm ▸ hw.weak)
theorem interval {z:Patch} (ht:0<u) (hh:Vale.depth z<0) (hv:0<Vale.depth (shiftZ a r (z,u))):
    ∃t∈Ioo 0 u,(∀s∈Ico 0 t,Vale.depth (shiftZ a r (z,s))<0)∧Vale.depth (shiftZ a r (z,t))=0:=by
  rw [shift_depth] at hv
  let k:=r-(z.2.1-a)^2
  have hk:0<k:=pos_of_mul_pos_right (show 0<u*k by dsimp [k];linarith only [hh,hv]) ht.le
  let t:= -Vale.depth z/k
  have he:t*k= -Vale.depth z:=div_mul_cancel₀ _ hk.ne'
  refine ⟨t,⟨div_pos (neg_pos.mpr hh) hk,(div_lt_iff₀ hk).mpr ?_⟩,?_,?_⟩
  · dsimp [k];linarith only [hv]
  · intro s hs;rw [shift_depth]
    change Vale.depth z+s*k<0
    linarith only [he,mul_lt_mul_of_pos_right hs.2 hk]
  rw [shift_depth,show r-(z.2.1-a)^2=k from rfl,he,add_neg_cancel]
theorem high (h:Mark p) (hr:0<r) (hu:0<u):
    ∀ᶠz in 𝓝 (code p),0<Vale.depth (shiftZ p.A r (z,u)):=by
  simp only [shift_depth]
  have hc:ContinuousAt (fun z:Patch=>Vale.depth z+u*(r-(z.2.1-p.A)^2)) (code p):=by
    have hd:ContinuousAt Vale.depth (code p):=((Vale.Germ.mark_reg h.toArea.toIndex).continuousAt.snd.comp (f:=fun z:Patch=>((0:ℝ),z)) (x:=code p) (continuousAt_const.prodMk continuousAt_id))
    fun_prop
  apply hc.eventually_const_lt
  dsimp only
  rw [Vale.depth_zero h,show (code p).2.1=p.A from rfl,sub_self,zero_pow two_ne_zero,sub_zero,zero_add]
  exact mul_pos hu hr
end Chambers.Skies.Median.Haven.Poplar