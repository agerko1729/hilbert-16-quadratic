import SkiesCoastLand261
import SkiesJetSink261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {s t:ℝ}
def exchange (w:Data) (t:ℝ):Data:={w with A:=w.A+t,B:=w.B-t}
def shore (w:Data) (t:ℝ):Data:=atRate (exchange w t) 0
def floorGap (w:Data):=1/((w.k-1)/w.C+1/u w)
theorem shore_start (h:w.Roots) (hz:Weak w):shore w 0=w:=by
  unfold shore;rw [show exchange w 0=w by simp [exchange],weak_zero h hz]
theorem shore_smooth (w:Data) (t:ℝ):Data.Smooth (shore w) t:=by
  apply smooth_fix (F:=exchange w) _ 0;constructor <;>unfold exchange <;>fun_prop
theorem shore_H (w:Data) (t:ℝ):H (shore w t)=H w:=by
  unfold H split Data.D rise shore atRate Data.skew exchange;ring
theorem shore_b (w:Data) (t:ℝ):b (shore w t)=b w-t:=by
  change w.B-t-w.C=w.B-w.C-t;ring
theorem floor_pos (h:w.Roots):0<floorGap w:=one_div_pos.mpr (add_pos (div_pos (sub_pos.mpr h.k) h.hC) (one_div_pos.mpr (posU h)))
theorem floor_inv (w:Data):1/floorGap w=(w.k-1)/w.C+1/u w:=by simp [floorGap]
theorem frost (h:w.Roots) (hl:J w<0):floorGap w<b w:=by
  by_contra! he
  have hv:=one_div_le_one_div_of_le (posB h) he
  rw [floor_inv] at hv
  unfold J at hl;linarith only [hv,hl]
theorem shore_roots (h:w.Roots) (ht:t∈Icc 0 (b w-floorGap w)):(exchange w t).Roots:=by
  have hv:=floor_pos h
  obtain ⟨ht,hb⟩:=ht
  unfold b at hb
  exact ⟨h.k,by change w.B-t<w.A+t;linarith only [ht,h.hA],by change w.C<w.B-t;linarith only [hb,hv],h.hC,h.v⟩
theorem shore_fits (h:w.Roots) (ht:t∈Icc 0 (b w-floorGap w)):J (shore w t)≤0:=by
  have hv:floorGap w≤b (shore w t):=by rw [shore_b];linarith only [ht.2]
  have he:=one_div_le_one_div_of_le (floor_pos h) hv
  rw [floor_inv] at he
  change 1/b (shore w t)-(w.k-1)/w.C-1/u w≤0
  linarith only [he]
theorem stroll (h:w.Roots) (hw:Weak w) (hu:test w≤0)
    (hr:∀t∈Icc 0 (b w-floorGap w),test (shore w t)≤0→Lifted 1 (shore w t)):Jet.Linked w:=by
  let m:=b w-floorGap w
  have hm:0<m:=sub_pos.mpr (frost h (low_J h hu))
  have hR (t:ℝ) (ht:t∈Icc 0 m):(shore w t).Roots:=at_roots (shore_roots h ht) 0
  have hW (t:ℝ) (ht:t∈Icc 0 m):Weak (shore w t):=at_weak (shore_roots h ht)
  have hh (t:ℝ) (ht:t∈Icc 0 m):Lifted 1 (shore w t):=by
    rcases le_or_gt (test (shore w t)) 0 with he|he
    · exact hr _ ht he
    exact (show Sheet (shore w t) from ⟨hR t ht,hW t ht,he⟩).below (.inr (shore_fits h ht))
  have hj:=Median.arc hm.le (fun t _=>shore_smooth w t) hR hh
  rw [shore_start h hw] at hj
  have hx:m∈Icc 0 m:=⟨hm.le,le_rfl⟩
  have ht:0<test (shore w m):=by
    apply (gapJ (hR _ hx)).mpr
    change (w.k-1)/w.C<1/b (shore w m)
    rw [shore_b,show b w-m=floorGap w by unfold m;ring,floor_inv]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (posU h))
  exact ⟨_,⟨hR _ hx,hW _ hx,ht⟩,.inr (shore_fits h hx),hj⟩
theorem Land.linked (h:Land w):Jet.Linked w:=by
  apply stroll h.roots h.weak h.south
  intro t ht hu
  have hp:=shore_roots h.roots ht
  exact (show Land (shore w t) from ⟨at_roots hp 0,at_weak hp,hu,by rw [shore_H];exact h.ridge⟩).lift
end Chambers.Skies.Median.Coast