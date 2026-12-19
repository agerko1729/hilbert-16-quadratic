import SkiesPoplarUp261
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

def turn (a r:ℝ) (w:SurfacePair×ℝ):SurfacePair:=(w.1.1,shiftZ a r (w.1.2,w.2))
@[simp] theorem turn_zero (a r:ℝ) (w:SurfacePair):turn a r (w,0)=w:=by simp [turn]
theorem turn_reg (a r:ℝ):ContDiff ℝ 1 (turn a r):=by
  have h:=shift_reg a r
  unfold turn;fun_prop
open Vale Motion RootsChart in
theorem spark (h:Mark p) (hi:Pin p (vertex p) i) (hr:0<r):
    ∀ᶠw in 𝓝 (((0:ℝ),code p),(0:ℝ)),Cross (form w.1.2) (i w.1.2) w.1.1→0<w.2→
    0<δ (form (turn p.A r w).2).field (i (turn p.A r w).2) w.1.1:=by
  obtain ⟨H⟩:=(Vale.point_trace h).sectionFlow
  let F:=turn p.A r
  let z:SurfacePair:=(0,code p)
  have hF:ContDiffAt ℝ 1 F (z,0):=(turn_reg ..).contDiffAt
  have hT:ContDiffAt ℝ 1 (normal i H) (F (z,0)):=by rw [show F (z,0)=z from turn_zero ..];exact normal_reg h hi
  have hs:=signed_c₁ (b:=true) (hT.comp (z,0) hF) (up h hi hr)
  have hu:Tendsto F (𝓝 (z,0)) (𝓝 z):=by simpa only [F,turn_zero] using hF.continuousAt.tendsto
  have hc:=Vale.Germ.physical h hi H
  filter_upwards [hs,hu.eventually hc,continuousAt_fst.eventually hc] with w hs ha hb hy ht
  have hp:=hy.ray.pos
  have hv:normal i H w.1=0:=(mul_eq_zero.mp ((hb hp).2.symm.trans (sub_eq_zero.mpr hy.fix))).resolve_left hp.ne'
  have hl:normal i H w.1<normal i H (F w):=by simpa [signed,F] using hs ht
  exact (mul_pos hp (hv.symm.trans_lt hl)).trans_eq ((ha hp).2).symm
def Glow (p:Params) (m:Plane) (J:ℝ):=Core p m J ∧ ∃I∈Ioo 0 J,0<δ p.field m I
open FourCycles.Restoration FourCycles.Confinement in
theorem Glow.hit (h:Glow p m J) (hz:p.field.eval m=0) (hy:0<m.2):
    ∃x,Cross p m x∧deriv (δ p.field m) x≤0:=by
  obtain ⟨I,hI,hu⟩:=h.2
  have hf(t)(ht:t∈Icc I J):=h.1.2.1 t ⟨hI.1.trans_le ht.1,ht.2⟩
  obtain ⟨x,hx,hh,hk⟩:=find_cross false (f:=δ p.field m) hI.2
    (fun t ht=>((hf t ht).regular hz).1.sub analyticAt_id) ⟨hu.le,h.1.2.2.le⟩
  exact ⟨x,⟨hz,hy,hf _ hx,sub_eq_zero.mp hh⟩,hk⟩
theorem Glow.banked (h:Glow p m J) (ht:p.field.trace m<0):∃I J,Banked p m I J:=by
  obtain ⟨I,hI,hu⟩:=h.2
  exact ⟨I,J,h.1,hI.1,hI.2,hu,ht⟩
theorem Glow.near (h:Glow p (vertex p) J) (hg:Mark p) (hi:Pin p (vertex p) i):
    ∀ᶠz in 𝓝 (code p),Glow (form z) (i z) J:=by
  obtain ⟨I,hI,hu⟩:=h.2
  have hr:=h.1.2.1 I ⟨hI.1,hI.2.le⟩
  have hh:=Vale.echo_cont hg.toArea.toIndex hi hg.zero hr
  have ht:0<δ (form (code p)).field (i (code p)) I:=by rw [hi.point];exact hu
  filter_upwards [h.1.stays hg hi,hh.eventually_const_lt ht] with z hc hu using ⟨hc,I,hI,hu⟩
end Chambers.Skies.Median.Haven.Poplar