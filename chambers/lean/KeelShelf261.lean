import KeelLane261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet.Basin (leave mild blue)
structure Shore (v:Site):Prop where
  well:High (decode v)
  excess:Excess v
  tall:2<(decode v).A
  wet:Wet v
  soft:mild (decode v)
  space:leave (decode v)
structure Initial (v:Site):Prop extends Shore v where
  active:0<(decode v).α
theorem first (h:blue v) (hw:Wet v):Initial v:=⟨⟨h.1,h.2.1,h.2.2.2.1,hw,h.2.2.2.2.1,h.2.2.2.2.2⟩,h.2.2.1⟩
theorem Shore.peak (h:Shore v):∃ a,Peak v a:=Shoal.peak h.well h.excess
theorem Initial.pos (h:Initial v):0<edge v:= pos_of_mul_pos_left (h.active.trans_eq (size h.well).symm) (rated h.well).le
theorem alpha (h:High (decode v)) (x:ℝ):(decode (lane v x)).α=(edge v-x)*rate v:=by
  rw [(changes ..).1,sub_mul,size h]
theorem Initial.shift (h:Initial v) (ht:x∈Icc 0 (edge v)):Shore (lane v x):=by
  have ha:0≤(decode (lane v x)).α:=by rw [alpha h.well];exact mul_nonneg (sub_nonneg.mpr ht.2) (rated h.well).le
  have hb:=mul_le_mul_of_nonneg_left (balance h.well).le ht.1
  have hs:mild (decode (lane v x)):=by
    unfold mild
    rw [(changes ..).1,(changes ..).2,show (decode (lane v x)).A=(decode v).A from rfl]
    have hh:=h.soft;unfold mild at hh
    linarith only [hh,hb,mul_nonneg ht.1 (rated h.well).le]
  have hl:leave (decode (lane v x)):=by
    unfold leave
    rw [(changes ..).1,(changes ..).2,show (decode (lane v x)).A=(decode v).A from rfl,
      show (decode (lane v x)).θ=(decode v).θ from rfl]
    have hh:=h.space;unfold leave at hh
    linarith only [hh,hb]
  have he:Excess (lane v x):=sub_pos.mp (pos_of_mul_pos_right (ha.trans_lt hl) h.well.mode.1.le)
  have hq:(decode (lane v x)).angular:=h.well.bound.1
  have hw:High (decode (lane v x)):=⟨h.well.mode,⟨hq,h.well.bound.2.1,ha,he.le⟩,h.well.tall⟩
  obtain ⟨y,hy,hh⟩:=beyond h.well h.wet h.tall.le h.space h.soft
  have hp:weight v<y:=hy
  refine ⟨hw,he,h.tall,⟨-y,neg_neg_of_pos ((plus h.well).1.trans hp),?_⟩,hs,hl⟩
  rw [value]
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr hp.le)]
theorem Initial.step (h:Initial v) (ht:x∈Ico 0 (edge v)):Initial (lane v x):=by
  refine ⟨h.shift (Ico_subset_Icc_self ht),?_⟩
  rw [alpha h.well];exact mul_pos (sub_pos.mpr ht.2) (rated h.well)
theorem Initial.frame (h:Initial v) (hn:¬circuit (F v)):∃a,Frame v a:=by
  obtain ⟨a,ha⟩:=h.toShore.peak
  exact ⟨a,(ha.regular_near h.active).self_of_nhds h.wet hn⟩
theorem Initial.place (h:Initial v):Place v:=⟨h.well.mode,h.well,h.excess,h.wet,h.active⟩
theorem Initial.blue (h:Initial v):blue v:=⟨h.well,h.excess,h.active,h.tall,h.soft,h.space⟩
theorem Initial.near (h:Initial v):∀ᶠ w in 𝓝 v,Initial w:=
  (h.blue.near.and (h.wet.near h.well.mode.2.2.1)).mono fun _ hh=>first hh.1 hh.2
end Chambers.Sct.Jump.Shoal.Keel
